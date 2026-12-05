module

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.DividedPowerSequence

/-!
# Baxter–Spitzer Iterated Divided Powers and Formal Generating Series

This module develops the division-free Baxter–Spitzer divided-power calculus and formal generating
series for Rota–Baxter operators of weight $0$ over commutative semirings and commutative rings.
Given an $R$-linear endomorphism $P : A \to_R A$ on a unital associative $R$-algebra $A$, the
iterated divided powers $P^{[n]}(x)$ are defined recursively by $P^{[0]}(x) = 1$ and
$P^{[n + 1]}(x) = P(x \cdot P^{[n]}(x))$. When $A$ is commutative and $P$ is a Rota–Baxter
operator of weight $0$, strong induction on $m + n$ via Pascal's identity proves the division-free
Chu–Vandermonde divided-power law
$P^{[m]}(x) P^{[n]}(x) = \binom{m + n}{m} P^{[m + n]}(x)$ and the factorial power identity
$(P(x))^n = n!\, P^{[n]}(x)$. Assembling these iterates into the formal Spitzer–Baxter power
series $E_P(x) = \sum_{n = 0}^\infty P^{[n]}(x) X^n \in A[\![X]\!]$ yields units in $A[\![X]\!]$
whenever $A$ is a ring, and bridges directly to
`PowerSeries.coeff_mul_coeff_mul_eq_choose_nsmul` to show that Cauchy products
$E_{P_1}(x) E_{P_2}(y)$ preserve constant term $1$ and the divided-power coefficient relations.

## Main declarations

- `RotaBaxter.iteratedDivPow`, `RotaBaxterOperator.iteratedDivPow`,
  `IsRotaBaxterHom.map_iteratedDivPow`, `RotaBaxterHom.map_iteratedDivPow`: recursive iterated
  divided powers $P^{[n]}(x)$, scaling laws in the argument and operator, and naturality along
  unital Rota–Baxter homomorphisms.
- `IsRotaBaxterOperator.iteratedDivPow_mul_iteratedDivPow`,
  `IsRotaBaxterOperator.pow_apply_eq_factorial_nsmul_iteratedDivPow`,
  `RotaBaxterOperator.iteratedDivPow_mul_iteratedDivPow`,
  `RotaBaxterOperator.pow_apply_eq_factorial_nsmul_iteratedDivPow`: division-free Chu–Vandermonde
  divided-power multiplication law and factorial power identity for weight-$0$ Rota–Baxter
  operators.
- `RotaBaxter.spitzerSeries`, `RotaBaxterOperator.spitzerSeries`,
  `RotaBaxter.isUnit_spitzerSeries`,
  `IsRotaBaxterOperator.coeff_spitzerSeries_mul_coeff_spitzerSeries`,
  `IsRotaBaxterOperator.coeff_spitzerSeries_mul_spitzerSeries`,
  `RotaBaxterOperator.coeff_spitzerSeries_mul_spitzerSeries`: formal Spitzer–Baxter generating
  series $E_P(x) \in A[\![X]\!]$, invertibility over rings, and Cauchy product closure of the
  divided-power coefficient relations.
- `RotaBaxter.iteratedDivPow_dualEpsOp_ge_two`, `RotaBaxter.spitzerSeries_dualEpsOperator_one`,
  `RotaBaxter.spitzerSeries_dualEpsOperator_one_ne_one`,
  `RotaBaxter.iteratedDivPow_id_int_mul_ne`: nontrivial linear truncation
  $E_D(1) = 1 + \varepsilon X$ on $R[\varepsilon]$ and negative counterexamples on $\mathbb{Z}$.
-/

@[expose] public section

/-! ### 1. Iterated divided powers -/

section IteratedDivPow

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A]

namespace RotaBaxter

/-- Given an $R$-linear map $P : A \to_R A$ on a semiring $A$ equipped with an $R$-module
structure, the iterated divided powers $P^{[n]}(x) \in A$ are defined recursively for
$n \in \mathbb{N}$ by $P^{[0]}(x) = 1$ and $P^{[n + 1]}(x) = P(x \cdot P^{[n]}(x))$. -/
def iteratedDivPow (P : A →ₗ[R] A) : ℕ → A → A
  | 0, _ => 1
  | n + 1, x => P (x * iteratedDivPow P n x)

lemma iteratedDivPow_def (P : A →ₗ[R] A) (n : ℕ) (x : A) :
    iteratedDivPow P n x =
      match n with | 0 => 1 | n + 1 => P (x * iteratedDivPow P n x) := by
  cases n <;> rfl

/-- Degree-$0$ iterated divided power: $P^{[0]}(x) = 1$. -/
@[simp, grind =]
lemma iteratedDivPow_zero (P : A →ₗ[R] A) (x : A) : iteratedDivPow P 0 x = 1 := rfl

/-- Recursive step for iterated divided powers: $P^{[n + 1]}(x) = P(x \cdot P^{[n]}(x))$. -/
@[simp, grind =]
lemma iteratedDivPow_succ (P : A →ₗ[R] A) (n : ℕ) (x : A) :
    iteratedDivPow P (n + 1) x = P (x * iteratedDivPow P n x) := rfl

/-- Degree-$1$ iterated divided power: $P^{[1]}(x) = P(x)$. -/
@[grind =]
lemma iteratedDivPow_one (P : A →ₗ[R] A) (x : A) : iteratedDivPow P 1 x = P x := by
  simp only [iteratedDivPow_succ, iteratedDivPow_zero, mul_one]

/-- Positive-degree iterated divided powers of the zero operator vanish. -/
lemma iteratedDivPow_zero_op_succ (n : ℕ) (x : A) :
    iteratedDivPow (0 : A →ₗ[R] A) (n + 1) x = 0 := rfl

/-- Iterated divided powers of the zero operator evaluate to $1$ in degree $0$ and $0$ otherwise. -/
lemma iteratedDivPow_zero_op (n : ℕ) (x : A) :
    iteratedDivPow (0 : A →ₗ[R] A) n x = if n = 0 then 1 else 0 := by cases n <;> rfl

/-- Positive-degree iterated divided powers evaluated at $0 \in A$ vanish. -/
lemma iteratedDivPow_zero_elem_succ (P : A →ₗ[R] A) (n : ℕ) :
    iteratedDivPow P (n + 1) 0 = 0 := by rw [iteratedDivPow_succ, zero_mul, map_zero]

/-- Iterated divided powers evaluated at $0 \in A$ equal $1$ in degree $0$ and $0$ otherwise. -/
lemma iteratedDivPow_zero_elem (P : A →ₗ[R] A) (n : ℕ) :
    iteratedDivPow P n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      iteratedDivPow_zero_elem_succ]

/-- Iterated divided powers of the identity linear map equal ordinary powers $x^n$. -/
theorem iteratedDivPow_id (n : ℕ) (x : A) :
    iteratedDivPow (LinearMap.id : A →ₗ[R] A) n x = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDivPow_succ, ih, LinearMap.id_apply, ← pow_succ']

/-- When multiplication in $A$ is $R$-bilinear, iterated divided powers are homogeneous of degree
$n$ in the algebra argument: $P^{[n]}(c \cdot x) = c^n \cdot P^{[n]}(x)$. -/
theorem iteratedDivPow_smul_right [IsScalarTower R A A] [SMulCommClass R A A]
    (P : A →ₗ[R] A) (c : R) (n : ℕ) (x : A) :
    iteratedDivPow P n (c • x) = c ^ n • iteratedDivPow P n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDivPow_succ, ih, smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_succ', map_smul,
      ← iteratedDivPow_succ]

/-- When scalar multiplication commutes with left multiplication in $A$, scaling the operator by
$c \in R$ scales the $n$-th iterated divided power by $c^n$:
$(c \cdot P)^{[n]}(x) = c^n \cdot P^{[n]}(x)$. -/
theorem iteratedDivPow_smul_op [SMulCommClass R A A]
    (P : A →ₗ[R] A) (c : R) (n : ℕ) (x : A) :
    iteratedDivPow (c • P) n x = c ^ n • iteratedDivPow P n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDivPow_succ, ih, mul_smul_comm, LinearMap.smul_apply, map_smul, ← mul_smul,
      ← pow_succ', ← iteratedDivPow_succ]

end RotaBaxter

namespace IsRotaBaxterHom

/-- Every unital Rota–Baxter homomorphism $f : (A, P_1) \to_R (B, P_2)$ (satisfying $f(1) = 1$)
intertwines all iterated divided powers: $f(P_1^{[n]}(x)) = P_2^{[n]}(f(x))$. -/
theorem map_iteratedDivPow {B : Type*} [Semiring B] [Module R B]
    {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B} {f : A →ₗ[R] B}
    (hf : IsRotaBaxterHom P₁ P₂ f) (hf1 : f 1 = 1) (n : ℕ) (x : A) :
    f (RotaBaxter.iteratedDivPow P₁ n x) = RotaBaxter.iteratedDivPow P₂ n (f x) := by
  induction n with
  | zero => rw [RotaBaxter.iteratedDivPow_zero, RotaBaxter.iteratedDivPow_zero, hf1]
  | succ n ih =>
    rw [RotaBaxter.iteratedDivPow_succ, RotaBaxter.iteratedDivPow_succ, hf.map_op, hf.map_mul, ih]

end IsRotaBaxterHom

namespace RotaBaxterHom

/-- Every bundled Rota–Baxter morphism $f : (A, P_1) \to_R (B, P_2)$ preserving $1$ intertwines
all iterated divided powers: $f(P_1^{[n]}(x)) = P_2^{[n]}(f(x))$. -/
theorem map_iteratedDivPow {B : Type*} [Semiring B] [Module R B]
    {P₁ : A →ₗ[R] A} {P₂ : B →ₗ[R] B}
    (f : RotaBaxterHom P₁ P₂) (hf1 : f 1 = 1) (n : ℕ) (x : A) :
    f (RotaBaxter.iteratedDivPow P₁ n x) = RotaBaxter.iteratedDivPow P₂ n (f x) :=
  f.isRotaBaxterHom.map_iteratedDivPow hf1 n x

end RotaBaxterHom

namespace RotaBaxterOperator

variable {w : R}

/-- Iterated divided powers $P^{[n]}(x)$ of a bundled Rota–Baxter operator $P$. -/
def iteratedDivPow (P : RotaBaxterOperator w A) (n : ℕ) (x : A) : A :=
  RotaBaxter.iteratedDivPow P.toLinearMap n x

lemma iteratedDivPow_def (P : RotaBaxterOperator w A) (n : ℕ) (x : A) :
    P.iteratedDivPow n x = RotaBaxter.iteratedDivPow P.toLinearMap n x := rfl

@[simp, grind =]
lemma iteratedDivPow_zero (P : RotaBaxterOperator w A) (x : A) : P.iteratedDivPow 0 x = 1 := rfl

@[simp, grind =]
lemma iteratedDivPow_succ (P : RotaBaxterOperator w A) (n : ℕ) (x : A) :
    P.iteratedDivPow (n + 1) x = P (x * P.iteratedDivPow n x) := rfl

@[grind =]
lemma iteratedDivPow_one (P : RotaBaxterOperator w A) (x : A) : P.iteratedDivPow 1 x = P x :=
  RotaBaxter.iteratedDivPow_one P.toLinearMap x

lemma iteratedDivPow_zero_op_succ (n : ℕ) (x : A) :
    (0 : RotaBaxterOperator w A).iteratedDivPow (n + 1) x = 0 := rfl

lemma iteratedDivPow_zero_elem_succ (P : RotaBaxterOperator w A) (n : ℕ) :
    P.iteratedDivPow (n + 1) 0 = 0 :=
  RotaBaxter.iteratedDivPow_zero_elem_succ P.toLinearMap n

/-- Homogeneity of `RotaBaxterOperator.iteratedDivPow` in the algebra argument. -/
theorem iteratedDivPow_smul_right [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator w A) (c : R) (n : ℕ) (x : A) :
    P.iteratedDivPow n (c • x) = c ^ n • P.iteratedDivPow n x :=
  RotaBaxter.iteratedDivPow_smul_right P.toLinearMap c n x

/-- Scaling a bundled Rota–Baxter operator $P$ by $c \in R$ scales `iteratedDivPow` by $c^n$. -/
theorem iteratedDivPow_smul_op [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator w A) (c : R) (n : ℕ) (x : A) :
    (P.smul c).iteratedDivPow n x = c ^ n • P.iteratedDivPow n x :=
  RotaBaxter.iteratedDivPow_smul_op P.toLinearMap c n x

/-- Scalar action of $c \in R$ on a weight-$0$ `RotaBaxterOperator` scales `iteratedDivPow`. -/
theorem iteratedDivPow_smul_zero_weight [IsScalarTower R A A] [SMulCommClass R A A]
    (P : RotaBaxterOperator (0 : R) A) (c : R) (n : ℕ) (x : A) :
    (c • P).iteratedDivPow n x = c ^ n • P.iteratedDivPow n x :=
  RotaBaxter.iteratedDivPow_smul_op P.toLinearMap c n x

end RotaBaxterOperator

end IteratedDivPow

/-! ### 2. Chu–Vandermonde divided-power and factorial power identities -/

section DividedPowerIdentities

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Module R A]

namespace IsRotaBaxterOperator

/-- **Chu–Vandermonde divided-power identity** for a Rota–Baxter operator $P : A \to_R A$ of
weight $0$ on a commutative semiring $A$: for all $m, n \in \mathbb{N}$ and $x \in A$,
$P^{[m]}(x) P^{[n]}(x) = \binom{m + n}{m} P^{[m + n]}(x)$, proved without division by strong
induction on $m + n$. -/
theorem iteratedDivPow_mul_iteratedDivPow {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator (0 : R) P) (m n : ℕ) (x : A) :
    RotaBaxter.iteratedDivPow P m x * RotaBaxter.iteratedDivPow P n x =
      (m + n).choose m • RotaBaxter.iteratedDivPow P (m + n) x := by
  have hRB := (isRotaBaxterOperator_zero_weight_iff P).mp hP
  suffices ∀ N i j : ℕ, i + j = N →
      RotaBaxter.iteratedDivPow P i x * RotaBaxter.iteratedDivPow P j x =
        (i + j).choose i • RotaBaxter.iteratedDivPow P (i + j) x from
    this (m + n) m n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rintro (_ | m) (_ | n) rfl <;> [simp; simp; simp; skip]
    · have ihm := ih (m + 1 + n) (by omega) (m + 1) n rfl
      have ihn := ih (m + (n + 1)) (by omega) m (n + 1) rfl
      have hk : m + (n + 1) = m + 1 + n := by omega
      have hk1 : m + 1 + (n + 1) = (m + 1 + n) + 1 := by omega
      rw [hk] at ihn
      calc RotaBaxter.iteratedDivPow P (m + 1) x * RotaBaxter.iteratedDivPow P (n + 1) x
          = P (RotaBaxter.iteratedDivPow P (m + 1) x * (x * RotaBaxter.iteratedDivPow P n x) +
              (x * RotaBaxter.iteratedDivPow P m x) *
                RotaBaxter.iteratedDivPow P (n + 1) x) := by
            simp only [RotaBaxter.iteratedDivPow_succ]; rw [hRB]
        _ = P (x * (RotaBaxter.iteratedDivPow P (m + 1) x * RotaBaxter.iteratedDivPow P n x +
              RotaBaxter.iteratedDivPow P m x * RotaBaxter.iteratedDivPow P (n + 1) x)) := by
            rw [mul_left_comm _ x, mul_assoc x, ← mul_add]
        _ = P (x * (((m + 1 + n).choose m + (m + 1 + n).choose (m + 1)) •
              RotaBaxter.iteratedDivPow P (m + 1 + n) x)) := by
            rw [ihm, ihn, add_comm ((m + 1 + n).choose (m + 1) • _), ← add_nsmul]
        _ = (m + 1 + (n + 1)).choose (m + 1) •
              RotaBaxter.iteratedDivPow P (m + 1 + (n + 1)) x := by
            rw [← Nat.choose_succ_succ, mul_smul_comm, map_nsmul,
              ← RotaBaxter.iteratedDivPow_succ, hk1]

/-- **Factorial power identity** for a Rota–Baxter operator $P : A \to_R A$ of weight $0$ on a
commutative semiring $A$: $(P(x))^n = n!\, P^{[n]}(x)$ for all $n \in \mathbb{N}$ and $x \in A$. -/
theorem pow_apply_eq_factorial_nsmul_iteratedDivPow {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator (0 : R) P) (n : ℕ) (x : A) :
    (P x) ^ n = n.factorial • RotaBaxter.iteratedDivPow P n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (P x) ^ (n + 1)
        = (P x) ^ n * P x := pow_succ (P x) n
      _ = (n.factorial • RotaBaxter.iteratedDivPow P n x) *
            RotaBaxter.iteratedDivPow P 1 x := by rw [ih, RotaBaxter.iteratedDivPow_one]
      _ = n.factorial • (RotaBaxter.iteratedDivPow P n x * RotaBaxter.iteratedDivPow P 1 x) :=
          smul_mul_assoc _ _ _
      _ = n.factorial • ((n + 1).choose n • RotaBaxter.iteratedDivPow P (n + 1) x) := by
          rw [hP.iteratedDivPow_mul_iteratedDivPow n 1 x]
      _ = (n + 1).factorial • RotaBaxter.iteratedDivPow P (n + 1) x := by
          rw [Nat.choose_succ_self_right, ← mul_smul, Nat.mul_comm, ← Nat.factorial_succ]

end IsRotaBaxterOperator

namespace RotaBaxterOperator

/-- Bundled Chu–Vandermonde divided-power multiplication identity for a weight-$0$
`RotaBaxterOperator`: $P^{[m]}(x) P^{[n]}(x) = \binom{m + n}{m} P^{[m + n]}(x)$. -/
theorem iteratedDivPow_mul_iteratedDivPow (P : RotaBaxterOperator (0 : R) A) (m n : ℕ) (x : A) :
    P.iteratedDivPow m x * P.iteratedDivPow n x = (m + n).choose m • P.iteratedDivPow (m + n) x :=
  P.isRotaBaxterOperator.iteratedDivPow_mul_iteratedDivPow m n x

/-- Bundled factorial power identity for a weight-$0$ `RotaBaxterOperator`:
$(P(x))^n = n!\, P^{[n]}(x)$. -/
theorem pow_apply_eq_factorial_nsmul_iteratedDivPow (P : RotaBaxterOperator (0 : R) A) (n : ℕ)
    (x : A) : (P x) ^ n = n.factorial • P.iteratedDivPow n x :=
  P.isRotaBaxterOperator.pow_apply_eq_factorial_nsmul_iteratedDivPow n x

end RotaBaxterOperator

end DividedPowerIdentities

/-! ### 3. Formal Spitzer–Baxter generating series -/

section SpitzerSeriesSemiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A]

namespace RotaBaxter

/-- The formal Spitzer–Baxter generating series
$E_P(x) = \sum_{n = 0}^\infty P^{[n]}(x) X^n \in A[\![X]\!]$ associated to an $R$-linear map
$P : A \to_R A$ and an element $x \in A$. -/
def spitzerSeries (P : A →ₗ[R] A) (x : A) : PowerSeries A :=
  PowerSeries.mk fun n ↦ iteratedDivPow P n x

lemma spitzerSeries_def (P : A →ₗ[R] A) (x : A) :
    spitzerSeries P x = PowerSeries.mk fun n ↦ iteratedDivPow P n x := rfl

/-- The $n$-th coefficient of `RotaBaxter.spitzerSeries` is `RotaBaxter.iteratedDivPow`. -/
@[simp, grind =]
lemma coeff_spitzerSeries (P : A →ₗ[R] A) (x : A) (n : ℕ) :
    PowerSeries.coeff n (spitzerSeries P x) = iteratedDivPow P n x := PowerSeries.coeff_mk n _

/-- Every Spitzer–Baxter generating series has constant coefficient $1$. -/
@[simp, grind =]
lemma constantCoeff_spitzerSeries (P : A →ₗ[R] A) (x : A) :
    PowerSeries.constantCoeff (spitzerSeries P x) = 1 := PowerSeries.constantCoeff_mk

/-- The linear ($X^1$) coefficient of `RotaBaxter.spitzerSeries` at $x$ equals $P(x)$. -/
lemma coeff_one_spitzerSeries (P : A →ₗ[R] A) (x : A) :
    PowerSeries.coeff 1 (spitzerSeries P x) = P x := by
  rw [coeff_spitzerSeries, iteratedDivPow_one]

/-- Evaluated at $0 \in A$, the Spitzer–Baxter series equals $1 \in A[\![X]\!]$. -/
@[simp, grind =]
theorem spitzerSeries_zero_right (P : A →ₗ[R] A) : spitzerSeries P 0 = 1 :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_spitzerSeries, iteratedDivPow_zero_elem, PowerSeries.coeff_one]

/-- For the zero operator $0 : A \to_R A$, the Spitzer–Baxter series equals $1 \in A[\![X]\!]$. -/
@[simp, grind =]
theorem spitzerSeries_zero_op (x : A) : spitzerSeries (0 : A →ₗ[R] A) x = 1 :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_spitzerSeries, iteratedDivPow_zero_op, PowerSeries.coeff_one]

/-- The Cauchy product of any two Spitzer–Baxter series has constant coefficient $1$. -/
theorem constantCoeff_spitzerSeries_mul (P₁ P₂ : A →ₗ[R] A) (x y : A) :
    PowerSeries.constantCoeff (spitzerSeries P₁ x * spitzerSeries P₂ y) = 1 := by
  rw [map_mul, constantCoeff_spitzerSeries, constantCoeff_spitzerSeries, mul_one]

end RotaBaxter

namespace RotaBaxterOperator

variable {w : R}

/-- Formal Spitzer–Baxter generating series $E_P(x) \in A[\![X]\!]$ of a bundled
`RotaBaxterOperator`. -/
def spitzerSeries (P : RotaBaxterOperator w A) (x : A) : PowerSeries A :=
  RotaBaxter.spitzerSeries P.toLinearMap x

lemma spitzerSeries_def (P : RotaBaxterOperator w A) (x : A) :
    P.spitzerSeries x = RotaBaxter.spitzerSeries P.toLinearMap x := rfl

@[simp, grind =]
lemma coeff_spitzerSeries (P : RotaBaxterOperator w A) (x : A) (n : ℕ) :
    PowerSeries.coeff n (P.spitzerSeries x) = P.iteratedDivPow n x :=
  RotaBaxter.coeff_spitzerSeries P.toLinearMap x n

@[simp, grind =]
lemma constantCoeff_spitzerSeries (P : RotaBaxterOperator w A) (x : A) :
    PowerSeries.constantCoeff (P.spitzerSeries x) = 1 :=
  RotaBaxter.constantCoeff_spitzerSeries P.toLinearMap x

lemma coeff_one_spitzerSeries (P : RotaBaxterOperator w A) (x : A) :
    PowerSeries.coeff 1 (P.spitzerSeries x) = P x :=
  RotaBaxter.coeff_one_spitzerSeries P.toLinearMap x

@[simp, grind =]
theorem spitzerSeries_zero_right (P : RotaBaxterOperator w A) : P.spitzerSeries 0 = 1 :=
  RotaBaxter.spitzerSeries_zero_right P.toLinearMap

@[simp, grind =]
theorem spitzerSeries_zero_op (x : A) : (0 : RotaBaxterOperator w A).spitzerSeries x = 1 :=
  RotaBaxter.spitzerSeries_zero_op x

/-- The Cauchy product of any two bundled Spitzer–Baxter series has constant coefficient $1$. -/
theorem constantCoeff_spitzerSeries_mul {w₂ : R}
    (P₁ : RotaBaxterOperator w A) (P₂ : RotaBaxterOperator w₂ A) (x y : A) :
    PowerSeries.constantCoeff (P₁.spitzerSeries x * P₂.spitzerSeries y) = 1 :=
  RotaBaxter.constantCoeff_spitzerSeries_mul P₁.toLinearMap P₂.toLinearMap x y

end RotaBaxterOperator

end SpitzerSeriesSemiring

section SpitzerSeriesRing

variable {R A : Type*} [CommSemiring R] [Ring A] [Module R A]

namespace RotaBaxter

/-- Over any associative ring $A$ equipped with an $R$-module structure, every Spitzer–Baxter
generating series $E_P(x)$ has constant coefficient $1$ and is therefore a unit in $A[\![X]\!]$. -/
theorem isUnit_spitzerSeries (P : A →ₗ[R] A) (x : A) : IsUnit (spitzerSeries P x) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_spitzerSeries]
  exact isUnit_one

end RotaBaxter

namespace RotaBaxterOperator

variable {w : R}

/-- Over any associative ring $A$ equipped with an $R$-module structure, the Spitzer–Baxter
generating series $E_P(x)$ of a bundled `RotaBaxterOperator` is a unit in $A[\![X]\!]$. -/
theorem isUnit_spitzerSeries (P : RotaBaxterOperator w A) (x : A) : IsUnit (P.spitzerSeries x) :=
  RotaBaxter.isUnit_spitzerSeries P.toLinearMap x

end RotaBaxterOperator

end SpitzerSeriesRing

section SpitzerSeriesCommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Module R A]

namespace IsRotaBaxterOperator

/-- For a Rota–Baxter operator $P : A \to_R A$ of weight $0$ on a commutative semiring $A$, the
coefficients of the Spitzer–Baxter generating series $E_P(x)$ multiply like divided powers:
$c_m c_n = \binom{m + n}{m} c_{m + n}$. -/
theorem coeff_spitzerSeries_mul_coeff_spitzerSeries {P : A →ₗ[R] A}
    (hP : IsRotaBaxterOperator (0 : R) P) (x : A) (m n : ℕ) :
    PowerSeries.coeff m (RotaBaxter.spitzerSeries P x) *
        PowerSeries.coeff n (RotaBaxter.spitzerSeries P x) =
      (m + n).choose m • PowerSeries.coeff (m + n) (RotaBaxter.spitzerSeries P x) := by
  simp only [RotaBaxter.coeff_spitzerSeries]
  exact hP.iteratedDivPow_mul_iteratedDivPow m n x

/-- For any two weight-$0$ Rota–Baxter operators $P_1, P_2 : A \to_R A$ on a commutative semiring
$A$ and any $x, y \in A$, the Cauchy product $F = E_{P_1}(x) E_{P_2}(y)$ satisfies the
divided-power coefficient multiplication law $c_m c_n = \binom{m + n}{m} c_{m + n}$. -/
theorem coeff_spitzerSeries_mul_spitzerSeries {P₁ P₂ : A →ₗ[R] A}
    (hP₁ : IsRotaBaxterOperator (0 : R) P₁) (hP₂ : IsRotaBaxterOperator (0 : R) P₂)
    (x y : A) (m n : ℕ) :
    PowerSeries.coeff m (RotaBaxter.spitzerSeries P₁ x * RotaBaxter.spitzerSeries P₂ y) *
        PowerSeries.coeff n (RotaBaxter.spitzerSeries P₁ x * RotaBaxter.spitzerSeries P₂ y) =
      (m + n).choose m • PowerSeries.coeff (m + n)
        (RotaBaxter.spitzerSeries P₁ x * RotaBaxter.spitzerSeries P₂ y) :=
  PowerSeries.coeff_mul_coeff_mul_eq_choose_nsmul
    (hP₁.coeff_spitzerSeries_mul_coeff_spitzerSeries x)
    (hP₂.coeff_spitzerSeries_mul_coeff_spitzerSeries y) m n

/-- For any two weight-$0$ Rota–Baxter operators $P_1, P_2 : A \to_R A$ on a commutative semiring
$A$, the Cauchy product $E_{P_1}(x) E_{P_2}(y)$ has constant coefficient $1$ and divided-power
coefficients. -/
theorem spitzerSeries_mul_dividedPowers {P₁ P₂ : A →ₗ[R] A}
    (hP₁ : IsRotaBaxterOperator (0 : R) P₁) (hP₂ : IsRotaBaxterOperator (0 : R) P₂) (x y : A) :
    let F := RotaBaxter.spitzerSeries P₁ x * RotaBaxter.spitzerSeries P₂ y
    PowerSeries.constantCoeff F = 1 ∧
      ∀ m n : ℕ, PowerSeries.coeff m F * PowerSeries.coeff n F =
        (m + n).choose m • PowerSeries.coeff (m + n) F :=
  ⟨RotaBaxter.constantCoeff_spitzerSeries_mul P₁ P₂ x y,
    hP₁.coeff_spitzerSeries_mul_spitzerSeries hP₂ x y⟩

end IsRotaBaxterOperator

namespace RotaBaxterOperator

/-- Coefficients of the Spitzer–Baxter series of a bundled weight-$0$ `RotaBaxterOperator`
multiply like divided powers. -/
theorem coeff_spitzerSeries_mul_coeff_spitzerSeries (P : RotaBaxterOperator (0 : R) A)
    (x : A) (m n : ℕ) :
    PowerSeries.coeff m (P.spitzerSeries x) * PowerSeries.coeff n (P.spitzerSeries x) =
      (m + n).choose m • PowerSeries.coeff (m + n) (P.spitzerSeries x) :=
  P.isRotaBaxterOperator.coeff_spitzerSeries_mul_coeff_spitzerSeries x m n

/-- Cauchy product closure of the divided-power coefficient relations for any two bundled
weight-$0$ Rota–Baxter operators $P_1, P_2$ on a commutative semiring $A$. -/
theorem coeff_spitzerSeries_mul_spitzerSeries (P₁ P₂ : RotaBaxterOperator (0 : R) A)
    (x y : A) (m n : ℕ) :
    PowerSeries.coeff m (P₁.spitzerSeries x * P₂.spitzerSeries y) *
        PowerSeries.coeff n (P₁.spitzerSeries x * P₂.spitzerSeries y) =
      (m + n).choose m •
        PowerSeries.coeff (m + n) (P₁.spitzerSeries x * P₂.spitzerSeries y) :=
  P₁.isRotaBaxterOperator.coeff_spitzerSeries_mul_spitzerSeries P₂.isRotaBaxterOperator x y m n

/-- For any two bundled weight-$0$ Rota–Baxter operators $P_1, P_2$ on a commutative semiring $A$,
the Cauchy product $E_{P_1}(x) E_{P_2}(y)$ has constant coefficient $1$ and divided-power
coefficients. -/
theorem spitzerSeries_mul_dividedPowers (P₁ P₂ : RotaBaxterOperator (0 : R) A) (x y : A) :
    let F := P₁.spitzerSeries x * P₂.spitzerSeries y
    PowerSeries.constantCoeff F = 1 ∧
      ∀ m n : ℕ, PowerSeries.coeff m F * PowerSeries.coeff n F =
        (m + n).choose m • PowerSeries.coeff (m + n) F :=
  P₁.isRotaBaxterOperator.spitzerSeries_mul_dividedPowers P₂.isRotaBaxterOperator x y

end RotaBaxterOperator

end SpitzerSeriesCommSemiring

/-! ### 4. Dual-number linear truncation and counterexamples on `ℤ` -/

section DualNumberAndCounterexamples

namespace RotaBaxter

section DualNumbers

variable (R : Type*) [CommSemiring R]

/-- On $R[\varepsilon]$, the weight-$0$ Rota–Baxter operator $D(a + b\varepsilon) = a\varepsilon$
maps $1$ to $\varepsilon$. -/
@[simp, grind =]
lemma dualEpsOp_one : dualEpsOp R 1 = DualNumber.eps := by
  ext <;> simp [dualEpsOp_fst, dualEpsOp_snd]

/-- Iterated divided powers $D^{[n]}(x)$ of `RotaBaxter.dualEpsOp` vanish for $n \ge 2$. -/
theorem iteratedDivPow_dualEpsOp_ge_two {n : ℕ} (hn : 2 ≤ n) (x : DualNumber R) :
    iteratedDivPow (dualEpsOp R) n x = 0 := by
  match n, hn with
  | m + 2, _ =>
    rw [iteratedDivPow_succ, iteratedDivPow_succ]; ext
    · rw [dualEpsOp_fst, TrivSqZeroExt.fst_zero]
    · rw [dualEpsOp_snd, TrivSqZeroExt.fst_mul, dualEpsOp_fst, mul_zero, TrivSqZeroExt.snd_zero]

/-- Bundled version of `RotaBaxter.iteratedDivPow_dualEpsOp_ge_two`. -/
theorem iteratedDivPow_dualEpsOperator_ge_two {n : ℕ} (hn : 2 ≤ n) (x : DualNumber R) :
    (dualEpsOperator R).iteratedDivPow n x = 0 :=
  iteratedDivPow_dualEpsOp_ge_two R hn x

/-- For every $x \in R[\varepsilon]$, the Spitzer–Baxter generating series of
`RotaBaxter.dualEpsOp` truncates to the linear polynomial
$1 + D(x) X \in R[\varepsilon][\![X]\!]$. -/
theorem spitzerSeries_dualEpsOp (x : DualNumber R) :
    spitzerSeries (dualEpsOp R) x = 1 + PowerSeries.C (dualEpsOp R x) * PowerSeries.X := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [coeff_spitzerSeries, iteratedDivPow_dualEpsOp_ge_two R (by omega) x, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; simp

/-- Bundled version of `RotaBaxter.spitzerSeries_dualEpsOp`. -/
theorem spitzerSeries_dualEpsOperator (x : DualNumber R) :
    (dualEpsOperator R).spitzerSeries x =
      1 + PowerSeries.C (dualEpsOperator R x) * PowerSeries.X :=
  spitzerSeries_dualEpsOp R x

/-- On the algebra of dual numbers $R[\varepsilon]$ over any commutative semiring $R$, the
Spitzer–Baxter generating series of `RotaBaxter.dualEpsOperator` at $1$ equals the linear
polynomial $1 + \varepsilon X \in R[\varepsilon][\![X]\!]$. -/
theorem spitzerSeries_dualEpsOperator_one :
    (dualEpsOperator R).spitzerSeries 1 =
      1 + PowerSeries.C (DualNumber.eps : DualNumber R) * PowerSeries.X := by
  rw [spitzerSeries_dualEpsOperator, dualEpsOperator_apply, dualEpsOp_one]

/-- Over a nontrivial commutative semiring $R$, `(dualEpsOperator R).spitzerSeries 1` is distinct
from the constant series $1$, witnessing non-vacuity of the Baxter–Spitzer generating series. -/
theorem spitzerSeries_dualEpsOperator_one_ne_one [Nontrivial R] :
    (dualEpsOperator R).spitzerSeries 1 ≠ 1 := by
  intro h
  have h1 := congr_arg (PowerSeries.coeff 1) h
  simp only [RotaBaxterOperator.coeff_one_spitzerSeries, PowerSeries.coeff_one,
    one_ne_zero, ↓reduceIte] at h1
  exact dualEpsOperator_one_ne_zero R h1

end DualNumbers

/-- On $\mathbb{Z}$, the identity linear map $\mathrm{id}_{\mathbb{Z}}$ violates the
Chu–Vandermonde divided-power multiplication identity at $(m, n) = (1, 1)$ and $x = 1$
($1 \neq 2$), witnessing that the weight-$0$ Rota–Baxter hypothesis is indispensable. -/
theorem iteratedDivPow_id_int_mul_ne :
    iteratedDivPow (LinearMap.id : ℤ →ₗ[ℤ] ℤ) 1 1 *
        iteratedDivPow (LinearMap.id : ℤ →ₗ[ℤ] ℤ) 1 1 ≠
      (1 + 1).choose 1 • iteratedDivPow (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (1 + 1) 1 := by
  rw [iteratedDivPow_id, iteratedDivPow_id]; decide

/-- On $\mathbb{Z}$, the identity linear map $\mathrm{id}_{\mathbb{Z}}$ violates the factorial
power identity at $n = 2$ and $x = 1$ ($1 \neq 2$). -/
theorem pow_id_int_ne_factorial_nsmul_iteratedDivPow :
    ((LinearMap.id : ℤ →ₗ[ℤ] ℤ) 1) ^ 2 ≠
      (2 : ℕ).factorial • iteratedDivPow (LinearMap.id : ℤ →ₗ[ℤ] ℤ) 2 1 := by
  rw [iteratedDivPow_id, LinearMap.id_apply]; decide

end RotaBaxter

end DualNumberAndCounterexamples
