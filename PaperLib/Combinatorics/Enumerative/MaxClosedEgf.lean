module

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exponential-Rational Multivariate Power Series and Max-Closed Relation Generating Series

This module defines exponential-rational multivariate formal power series over $\mathbb{Q}$ (formal
power series $G \in \mathbb{Q}\llbracket x_i \rrbracket_{i \in \sigma}$ satisfying
$Q(e^{x_i}) G = P(e^{x_i})$ for polynomials $P, Q \in \mathbb{Q}[t_i]_{i \in \sigma}$ with
$Q \neq 0$), establishes the algebraic independence of $(e^{x_i})_{i \in \sigma}$ over
$\mathbb{Q}$, proves the subalgebra closure laws and linear-variable transcendence witness
$\neg\,\mathrm{IsExpRational}(x_i)$, and formulates the multivariate exponential generating series
for max-closed relations together with its exponential-rationality conjecture, under standard Lean
axioms.

A subset $R \subseteq \prod_{j=0}^{d-1} \{0, \dots, k_j - 1\}$ is a *max-closed relation* (or
subsemigroup under coordinatewise $\max$) if $(u \vee v) \in R$ whenever $u, v \in R$. For $d = 2$,
the number of max-closed relations on $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$ equals
Kaneko's negative-index poly-Bernoulli number $B_{m,n} = B_n^{(-m)}$, whose bivariate exponential
generating series is $e^{x+y} / (e^x + e^y - e^{x+y})$ (Masanobu Kaneko, *Poly-Bernoulli numbers*,
Journal de Théorie des Nombres de Bordeaux 9 (1997), 221–228; Donald E. Knuth, *The Art of Computer
Programming, Volume 4, Pre-Fascicle 8A: Parades and Poly-Bernoulli Numbers* (2024), Section 14 and
Problem 10). Whether the $d$-variable exponential generating series of max-closed relations is a
rational function of $e^{x_0}, \dots, e^{x_{d-1}}$ for $d \ge 3$ is an open problem
(`Combinatorics.MaxClosedEgfRationalityConjecture`).

## Main declarations

- `MvPowerSeries.IsExpRational`, `MvPowerSeries.isExpRational_def`,
  `MvPowerSeries.isExpRational_iff`: predicate characterizing
  $G \in \mathbb{Q}\llbracket x_i \rrbracket$ as a rational function of $(e^{x_i})_{i \in \sigma}$
  over $\mathbb{Q}$.
- `MvPowerSeries.aeval_formalExp_injective`, `MvPowerSeries.aeval_formalExp_ne_zero_iff`:
  injectivity of polynomial evaluation at $(e^{x_i})_{i \in \sigma}$ for arbitrary index types
  $\sigma$.
- `MvPowerSeries.isExpRational_zero`, `MvPowerSeries.isExpRational_one`,
  `MvPowerSeries.isExpRational_aeval_formalExp`, `MvPowerSeries.IsExpRational.neg`,
  `MvPowerSeries.IsExpRational.add`, `MvPowerSeries.IsExpRational.sub`,
  `MvPowerSeries.IsExpRational.mul`, `MvPowerSeries.IsExpRational.smul`,
  `MvPowerSeries.not_isExpRational_X`: subalgebra closure properties of `IsExpRational` and
  transcendence of every coordinate indeterminate $x_i$ over $\mathbb{Q}(e^{x_j} : j \in \sigma)$.
- `Combinatorics.MaxChainSemigroup`, `Combinatorics.PiMaxChainSemigroup`,
  `Combinatorics.maxClosedRelationEgf`: finite chain $\{0, \dots, n - 1\}$ as a commutative
  idempotent semigroup under $\max$, its $d$-fold product, and the $d$-variable exponential
  generating series of max-closed relations.
- `Combinatorics.MaxClosedEgfRationalityConjecture`,
  `Combinatorics.isExpRational_maxClosedRelationEgf_zero`,
  `Combinatorics.isExpRational_maxClosedRelationEgf_one`: open exponential-rationality conjecture
  for `maxClosedRelationEgf d` and unconditional proofs for $d = 0$ and $d = 1$.
-/

public section

namespace MvPowerSeries

/-! ### Exponential-rational multivariate power series over `ℚ` -/

/-- A multivariate formal power series $G \in \mathbb{Q}\llbracket x_i \rrbracket_{i \in \sigma}$
is *exponential-rational* if there exist polynomials $P, Q \in \mathbb{Q}[t_i]_{i \in \sigma}$ with
$Q \neq 0$ such that $Q(e^{x_i}) \cdot G = P(e^{x_i})$ in `MvPowerSeries σ ℚ`. -/
def IsExpRational {σ : Type*} (G : MvPowerSeries σ ℚ) : Prop :=
  ∃ P Q : MvPolynomial σ ℚ, Q ≠ 0 ∧
    (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
        (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) Q * G =
      (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
        (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) P

/-- Definitional unfolding of `MvPowerSeries.IsExpRational`. -/
theorem isExpRational_def {σ : Type*} (G : MvPowerSeries σ ℚ) :
    IsExpRational G = (∃ P Q : MvPolynomial σ ℚ, Q ≠ 0 ∧
      (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
          (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) Q * G =
        (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
          (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) P) := by
  rfl

/-- Characterization of `MvPowerSeries.IsExpRational` by a polynomial relation. -/
theorem isExpRational_iff {σ : Type*} (G : MvPowerSeries σ ℚ) :
    IsExpRational G ↔ ∃ P Q : MvPolynomial σ ℚ, Q ≠ 0 ∧
      (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
          (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) Q * G =
        (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
          (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) P := by
  rfl

private theorem hasSubst_formalLog_one_add_X (σ : Type*) :
    HasSubst (fun i : σ ↦ MvPowerSeries.formalLog (1 + MvPowerSeries.X i : MvPowerSeries σ ℚ)) := by
  classical
  refine ⟨fun i ↦ ?_, fun d ↦ ?_⟩
  · rw [MvPowerSeries.constantCoeff_formalLog (by simp)]
    exact IsNilpotent.zero
  · by_cases hd : d = 0
    · subst hd
      refine Set.Finite.subset Set.finite_empty fun i hi ↦ ?_
      rw [Set.mem_ofPred_eq, coeff_zero_eq_constantCoeff,
        MvPowerSeries.constantCoeff_formalLog (by simp)] at hi
      exact hi rfl
    · obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hd
      refine (Set.finite_singleton i₀).subset fun i hi ↦ ?_
      rw [Set.mem_ofPred_eq, MvPowerSeries.formalLog_def, add_sub_cancel_left,
        PowerSeries.coeff_subst_single] at hi
      by_contra hne
      rw [Set.mem_singleton_iff] at hne
      have hne_d : d ≠ Finsupp.single i (d i) := fun heq ↦ by
        have happ := DFunLike.congr_fun heq i₀
        rw [Finsupp.single_eq_of_ne (Ne.symm hne)] at happ
        exact Finsupp.mem_support_iff.mp hi₀ happ
      exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hne_d)

/-- Evaluating `MvPolynomial σ ℚ` at the formal exponentials `(formalExp (X i))_{i : σ}` is
injective for every index type `σ`, proved by formal logarithmic inversion `X_i ↦ log(1 + X_i)`. -/
theorem aeval_formalExp_injective (σ : Type*) :
    Function.Injective
      (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
        (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) := by
  let φ := MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
    (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))
  let b : σ → MvPowerSeries σ ℚ := fun i ↦ MvPowerSeries.formalLog (1 + MvPowerSeries.X i)
  have hb : MvPowerSeries.HasSubst b := hasSubst_formalLog_one_add_X σ
  let ψ : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
    MvPolynomial.aeval (fun i : σ ↦ (1 + MvPolynomial.X i : MvPolynomial σ ℚ))
  have hcomp : ∀ R : MvPolynomial σ ℚ,
      MvPowerSeries.subst b (φ R) = (ψ R : MvPowerSeries σ ℚ) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C r =>
      have hc : φ (MvPolynomial.C r) = MvPowerSeries.C r := by
        simp [φ, MvPowerSeries.algebraMap_apply]
      have hψc : ψ (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ r
      rw [hc, hψc, MvPolynomial.coe_C, MvPowerSeries.subst_C r]
    | add P₁ P₂ ih₁ ih₂ =>
      rw [map_add, MvPowerSeries.subst_add hb, ih₁, ih₂, map_add, MvPolynomial.coe_add]
    | mul_X P₁ i ih =>
      have hφX : φ (MvPolynomial.X i) = MvPowerSeries.formalExp (MvPowerSeries.X i) :=
        MvPolynomial.aeval_X _ i
      have hψX : ψ (MvPolynomial.X i) = 1 + MvPolynomial.X i := MvPolynomial.aeval_X _ i
      rw [map_mul, MvPowerSeries.subst_mul hb, ih, hφX,
        MvPowerSeries.subst_formalExp hb (by simp), MvPowerSeries.subst_X hb,
        MvPowerSeries.formalExp_formalLog (by simp), map_mul, hψX, MvPolynomial.coe_mul,
        MvPolynomial.coe_add, MvPolynomial.coe_one, MvPolynomial.coe_X]
  intro P Q hPQ
  change φ P = φ Q at hPQ
  have h1 := congrArg (MvPowerSeries.subst b) hPQ
  rw [hcomp P, hcomp Q, MvPolynomial.coe_inj] at h1
  let χ : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
    MvPolynomial.aeval (fun i : σ ↦ (MvPolynomial.X i - 1 : MvPolynomial σ ℚ))
  have hinv : χ.comp ψ = AlgHom.id ℚ _ := by
    ext i
    simp [χ, ψ]
  calc
    P = (χ.comp ψ) P := (DFunLike.congr_fun hinv P).symm
    _ = χ (ψ P) := rfl
    _ = χ (ψ Q) := congrArg χ h1
    _ = (χ.comp ψ) Q := rfl
    _ = Q := DFunLike.congr_fun hinv Q

/-- Polynomial evaluation at `(formalExp (X i))_{i : σ}` is nonzero if and only if the polynomial
is nonzero. -/
@[simp]
theorem aeval_formalExp_ne_zero_iff {σ : Type*} (Q : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
        (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) Q ≠ 0 ↔ Q ≠ 0 := by
  refine ⟨fun h hQ ↦ h (by simp [hQ]), fun hQ h ↦ hQ (aeval_formalExp_injective σ ?_)⟩
  simpa using h

/-- `0` is exponential-rational. -/
theorem isExpRational_zero {σ : Type*} : IsExpRational (0 : MvPowerSeries σ ℚ) :=
  ⟨0, 1, one_ne_zero, by simp⟩

/-- `1` is exponential-rational. -/
theorem isExpRational_one {σ : Type*} : IsExpRational (1 : MvPowerSeries σ ℚ) :=
  ⟨1, 1, one_ne_zero, by simp⟩

/-- Every polynomial in the formal exponentials `(formalExp (X i))_{i : σ}` is
exponential-rational. -/
theorem isExpRational_aeval_formalExp {σ : Type*} (P : MvPolynomial σ ℚ) :
    IsExpRational
      ((MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
        (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))) P) :=
  ⟨P, 1, one_ne_zero, by simp⟩

/-- Exponential-rational series are closed under negation. -/
theorem IsExpRational.neg {σ : Type*} {G : MvPowerSeries σ ℚ} (hG : IsExpRational G) :
    IsExpRational (-G) := by
  rcases hG with ⟨P, Q, hQ, hPQ⟩
  exact ⟨-P, Q, hQ, by rw [mul_neg, hPQ, map_neg]⟩

/-- Exponential-rational series are closed under addition. -/
theorem IsExpRational.add {σ : Type*} {G₁ G₂ : MvPowerSeries σ ℚ}
    (h₁ : IsExpRational G₁) (h₂ : IsExpRational G₂) : IsExpRational (G₁ + G₂) := by
  let φ := MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
    (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))
  rcases h₁ with ⟨P₁, Q₁, hQ₁, hPQ₁⟩
  rcases h₂ with ⟨P₂, Q₂, hQ₂, hPQ₂⟩
  change φ Q₁ * G₁ = φ P₁ at hPQ₁
  change φ Q₂ * G₂ = φ P₂ at hPQ₂
  refine ⟨P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
  change φ (Q₁ * Q₂) * (G₁ + G₂) = φ (P₁ * Q₂ + Q₁ * P₂)
  simp only [map_add, map_mul]
  calc
    (φ Q₁ * φ Q₂) * (G₁ + G₂) = (φ Q₁ * G₁) * φ Q₂ + φ Q₁ * (φ Q₂ * G₂) := by ring
    _ = φ P₁ * φ Q₂ + φ Q₁ * φ P₂ := by rw [hPQ₁, hPQ₂]

/-- Exponential-rational series are closed under subtraction. -/
theorem IsExpRational.sub {σ : Type*} {G₁ G₂ : MvPowerSeries σ ℚ}
    (h₁ : IsExpRational G₁) (h₂ : IsExpRational G₂) : IsExpRational (G₁ - G₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Exponential-rational series are closed under multiplication. -/
theorem IsExpRational.mul {σ : Type*} {G₁ G₂ : MvPowerSeries σ ℚ}
    (h₁ : IsExpRational G₁) (h₂ : IsExpRational G₂) : IsExpRational (G₁ * G₂) := by
  let φ := MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
    (fun i : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X i))
  rcases h₁ with ⟨P₁, Q₁, hQ₁, hPQ₁⟩
  rcases h₂ with ⟨P₂, Q₂, hQ₂, hPQ₂⟩
  change φ Q₁ * G₁ = φ P₁ at hPQ₁
  change φ Q₂ * G₂ = φ P₂ at hPQ₂
  refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
  change φ (Q₁ * Q₂) * (G₁ * G₂) = φ (P₁ * P₂)
  simp only [map_mul]
  calc
    (φ Q₁ * φ Q₂) * (G₁ * G₂) = (φ Q₁ * G₁) * (φ Q₂ * G₂) := by ring
    _ = φ P₁ * φ P₂ := by rw [hPQ₁, hPQ₂]

/-- Exponential-rational series are closed under `ℚ`-scalar multiplication. -/
theorem IsExpRational.smul {σ : Type*} (c : ℚ) {G : MvPowerSeries σ ℚ} (hG : IsExpRational G) :
    IsExpRational (c • G) := by
  rcases hG with ⟨P, Q, hQ, hPQ⟩
  refine ⟨c • P, Q, hQ, ?_⟩
  rw [mul_smul_comm, hPQ, AlgHom.map_smul_of_tower]

private theorem pderiv_aeval_formalExp {σ : Type*} (i : σ) (R : MvPolynomial σ ℚ) :
    MvPowerSeries.pderiv i
        ((MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
          (fun j : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X j))) R) =
      (MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
        (fun j : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X j)))
          (MvPolynomial.X i * MvPolynomial.pderiv i R) := by
  classical
  let φ := MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
    (fun j : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X j))
  change MvPowerSeries.pderiv i (φ R) = φ (MvPolynomial.X i * MvPolynomial.pderiv i R)
  induction R using MvPolynomial.induction_on with
  | C r =>
    simp [φ, Algebra.algebraMap_eq_smul_one, Derivation.map_smul]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, map_add, mul_add, map_add]
  | mul_X P j ih =>
    have hφXj : φ (MvPolynomial.X j) = MvPowerSeries.formalExp (MvPowerSeries.X j) :=
      MvPolynomial.aeval_X _ j
    rw [map_mul, Derivation.leibniz, ih, hφXj, MvPowerSeries.pderiv_formalExp (by simp) i,
      MvPowerSeries.pderiv_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, mul_add, map_add, map_mul, hφXj]
      ring
    · simp only [Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero, add_zero, map_mul, hφXj]
      ring

private theorem coeff_mul_derivative_top {A : Type*} [CommRing A] {m n : ℕ}
    (p q : Polynomial A) (hm : q.natDegree = m) (hn : p.natDegree = n) (hmn : 1 ≤ m + n) :
    (q * Polynomial.derivative p).coeff (m + n - 1) =
      q.coeff m * (p.coeff n * (n : A)) := by
  cases n with
  | zero =>
    have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
    rw [hp, Polynomial.derivative_C, mul_zero, Polynomial.coeff_zero, Nat.cast_zero, mul_zero,
      mul_zero]
  | succ n' =>
    rw [Polynomial.coeff_mul]
    have hmem : (m, n') ∈ Finset.antidiagonal (m + (n' + 1) - 1) := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (m, n') (fun uv huv hne ↦ ?_) (fun h ↦ absurd hmem h)]
    · rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
    · rw [Finset.mem_antidiagonal] at huv
      by_cases hum : m < uv.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hm ▸ hum), zero_mul]
      · have hvn : n' + 1 < uv.2 + 1 := by
          have hne1 : uv.1 ≠ m := fun h1 ↦ hne (Prod.ext h1 (by omega))
          omega
        have hc0 : p.coeff (uv.2 + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hn ▸ hvn)
        rw [Polynomial.coeff_derivative, hc0, zero_mul, mul_zero]

private theorem not_sq_eq_X_mul_wronskian {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {p q : Polynomial A} (hq : q ≠ 0) :
    q ^ 2 ≠ Polynomial.X * (q * Polynomial.derivative p - Polynomial.derivative q * p) := by
  intro heq
  have hp : p ≠ 0 := fun hp0 ↦ hq (mul_self_eq_zero.mp (by simpa [sq, hp0] using heq))
  let m := q.natDegree
  let n := p.natDegree
  by_cases hmn0 : m + n = 0
  · have hm0 : q.natDegree = 0 := by omega
    have hn0 : p.natDegree = 0 := by omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn0
    have h0 := heq
    rw [hqC, hpC, Polynomial.derivative_C, Polynomial.derivative_C, mul_zero, zero_mul, sub_self,
      mul_zero, ← hqC, sq] at h0
    exact hq (mul_self_eq_zero.mp h0)
  · have hmn1 : 1 ≤ m + n := by omega
    have hrhs_top :
        (Polynomial.X * (q * Polynomial.derivative p - Polynomial.derivative q * p)).coeff
          (m + n) = ((n : A) - (m : A)) * (q.coeff m * p.coeff n) := by
      rw [show m + n = (m + n - 1) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_sub,
        coeff_mul_derivative_top p q rfl rfl hmn1, mul_comm (Polynomial.derivative q) p,
        show m + n - 1 = n + m - 1 by omega,
        coeff_mul_derivative_top q p rfl rfl (by omega)]
      ring
    have hqm : q.coeff m ≠ 0 := fun h0 ↦ hq (Polynomial.leadingCoeff_eq_zero.mp h0)
    have hpn : p.coeff n ≠ 0 := fun h0 ↦ hp (Polynomial.leadingCoeff_eq_zero.mp h0)
    rcases lt_trichotomy n m with hlt | heq_deg | hgt
    · have hdeg_rhs :
          (Polynomial.X * (q * Polynomial.derivative p - Polynomial.derivative q * p)).coeff
            (2 * m) = 0 := by
        rw [show 2 * m = (2 * m - 1) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_sub]
        have h1 : (q * Polynomial.derivative p).coeff (2 * m - 1) = 0 := by
          rcases eq_or_ne n 0 with hn0 | hn0
          · rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, Polynomial.derivative_C, mul_zero,
              Polynomial.coeff_zero]
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
              calc (q * Polynomial.derivative p).natDegree
                  ≤ q.natDegree + (Polynomial.derivative p).natDegree := Polynomial.natDegree_mul_le
                _ ≤ m + (n - 1) := Nat.add_le_add_left (Polynomial.natDegree_derivative_le p) m
                _ < 2 * m - 1 := by omega)
        have h2 : (Polynomial.derivative q * p).coeff (2 * m - 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            calc (Polynomial.derivative q * p).natDegree
                ≤ (Polynomial.derivative q).natDegree + p.natDegree := Polynomial.natDegree_mul_le
              _ ≤ (m - 1) + n := Nat.add_le_add_right (Polynomial.natDegree_derivative_le q) n
              _ < 2 * m - 1 := by omega)
        rw [h1, h2, sub_self]
      have hlhs : (q ^ 2).coeff (2 * m) ≠ 0 := by
        rw [sq, show 2 * m = q.natDegree + q.natDegree by omega,
          Polynomial.coeff_mul_degree_add_degree]
        exact mul_ne_zero hqm hqm
      exact hlhs (heq ▸ hdeg_rhs)
    · have hlhs : (q ^ 2).coeff (m + m) ≠ 0 := by
        rw [sq, show m + m = q.natDegree + q.natDegree by omega,
          Polynomial.coeff_mul_degree_add_degree]
        exact mul_ne_zero hqm hqm
      rw [heq_deg, sub_self, zero_mul] at hrhs_top
      exact hlhs (heq ▸ hrhs_top)
    · have hlhs : (q ^ 2).coeff (m + n) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          calc (q ^ 2).natDegree ≤ 2 * q.natDegree := Polynomial.natDegree_pow_le
            _ = 2 * m := rfl
            _ < m + n := by omega)
      have hdiff : ((n : A) - (m : A)) ≠ 0 := by
        rw [← Nat.cast_sub hgt.le]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hrhs_ne :
          (Polynomial.X * (q * Polynomial.derivative p - Polynomial.derivative q * p)).coeff
            (m + n) ≠ 0 := by
        rw [hrhs_top]
        exact mul_ne_zero hdiff (mul_ne_zero hqm hpn)
      exact hrhs_ne (heq ▸ hlhs)

/-- Every coordinate indeterminate `X i : MvPowerSeries σ ℚ` is transcendental over
`ℚ(e^{X_j} : j ∈ σ)`; in particular, `¬ IsExpRational (X i)`. -/
theorem not_isExpRational_X {σ : Type*} (i : σ) :
    ¬ IsExpRational (MvPowerSeries.X i : MvPowerSeries σ ℚ) := by
  classical
  rintro ⟨P, Q, hQ, hPQ⟩
  let φ := MvPolynomial.aeval (R := ℚ) (S₁ := MvPowerSeries σ ℚ)
    (fun j : σ ↦ MvPowerSeries.formalExp (MvPowerSeries.X j))
  change φ Q * MvPowerSeries.X i = φ P at hPQ
  have hderiv := congrArg (MvPowerSeries.pderiv i) hPQ
  rw [Derivation.leibniz, pderiv_aeval_formalExp, pderiv_aeval_formalExp,
    MvPowerSeries.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one] at hderiv
  change φ Q + MvPowerSeries.X i * φ (MvPolynomial.X i * MvPolynomial.pderiv i Q) =
    φ (MvPolynomial.X i * MvPolynomial.pderiv i P) at hderiv
  have hmul : φ (MvPolynomial.X i * MvPolynomial.pderiv i Q * P + Q ^ 2) =
      φ (MvPolynomial.X i * (Q * MvPolynomial.pderiv i P)) := by
    simp only [map_add, map_mul, sq]
    calc
      φ (MvPolynomial.X i) * φ (MvPolynomial.pderiv i Q) * φ P + φ Q * φ Q
        = φ (MvPolynomial.X i) * φ (MvPolynomial.pderiv i Q) * (φ Q * MvPowerSeries.X i) +
            φ Q * φ Q := by rw [hPQ]
      _ = φ Q * (φ Q + MvPowerSeries.X i * (φ (MvPolynomial.X i) *
            φ (MvPolynomial.pderiv i Q))) := by ring
      _ = φ Q * (φ (MvPolynomial.X i) * φ (MvPolynomial.pderiv i P)) := by
          rw [← map_mul, hderiv, map_mul]
      _ = φ (MvPolynomial.X i) * (φ Q * φ (MvPolynomial.pderiv i P)) := by ring
  have hpoly := aeval_formalExp_injective σ hmul
  have hwronsk : Q ^ 2 = MvPolynomial.X i *
      (Q * MvPolynomial.pderiv i P - MvPolynomial.pderiv i Q * P) := by
    linear_combination hpoly
  let e : Option {j : σ // j ≠ i} ≃ σ :=
    { toFun := fun o ↦ o.elim i Subtype.val
      invFun := fun j ↦ if h : j = i then none else some ⟨j, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.2]
      right_inv := fun j ↦ by by_cases h : j = i <;> simp [h] }
  let Φ : MvPolynomial σ ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial {j : σ // j ≠ i} ℚ) :=
    (MvPolynomial.renameEquiv ℚ e.symm).trans (MvPolynomial.optionEquivLeft ℚ {j : σ // j ≠ i})
  have hΦX : Φ (MvPolynomial.X i) = Polynomial.X := by
    simp [Φ, e]
  have hΦpderiv : ∀ R : MvPolynomial σ ℚ,
      Φ (MvPolynomial.pderiv i R) = Polynomial.derivative (Φ R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C r =>
      simp [Φ]
    | add R₁ R₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, map_add, Polynomial.derivative_add]
    | mul_X R₁ j ih =>
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, ih,
        map_mul Φ R₁ (MvPolynomial.X j), Polynomial.derivative_mul]
      by_cases hji : j = i
      · subst hji
        simp [hΦX]
      · have hΦXj : Φ (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hji⟩) := by
          simp [Φ, e, hji]
        simp [hji, hΦXj]
  have hΦeq := congrArg Φ hwronsk
  rw [map_pow, map_mul, map_sub, map_mul, map_mul, hΦX, hΦpderiv P, hΦpderiv Q] at hΦeq
  exact not_sq_eq_X_mul_wronskian (fun h0 ↦ hQ (Φ.injective (h0.trans (map_zero Φ).symm))) hΦeq

end MvPowerSeries

namespace Combinatorics

/-! ### Finite max-chain semigroups and the max-closed relation EGF conjecture -/

/-- The finite chain `{0, …, n - 1}` (`Fin n`) equipped with the commutative idempotent semigroup
operation `max` (valid for every `n : ℕ`, including empty `n = 0`). -/
@[ext]
structure MaxChainSemigroup (n : ℕ) where
  /-- The underlying element of `Fin n`. -/
  val : Fin n
deriving DecidableEq

namespace MaxChainSemigroup

/-- Canonical equivalence `MaxChainSemigroup n ≃ Fin n`. -/
def equivFin (n : ℕ) : MaxChainSemigroup n ≃ Fin n where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivFin_apply {n : ℕ} (x : MaxChainSemigroup n) : equivFin n x = x.val := by rfl

@[simp, grind =]
theorem equivFin_symm_apply {n : ℕ} (i : Fin n) : (equivFin n).symm i = ⟨i⟩ := by rfl

/-- `Fintype` instance on `MaxChainSemigroup n`. -/
instance instFintype (n : ℕ) : Fintype (MaxChainSemigroup n) :=
  Fintype.ofEquiv (Fin n) (equivFin n).symm

/-- Commutative semigroup structure on `MaxChainSemigroup n` given by `max`. -/
instance instCommSemigroup (n : ℕ) : CommSemigroup (MaxChainSemigroup n) where
  mul x y := ⟨max x.val y.val⟩
  mul_assoc x y z := MaxChainSemigroup.ext (max_assoc x.val y.val z.val)
  mul_comm x y := MaxChainSemigroup.ext (max_comm x.val y.val)

@[simp, grind =]
theorem val_mul {n : ℕ} (x y : MaxChainSemigroup n) : (x * y).val = max x.val y.val := by rfl

@[simp, grind =]
theorem mul_self {n : ℕ} (x : MaxChainSemigroup n) : x * x = x :=
  MaxChainSemigroup.ext (max_self x.val)

/-- `MaxChainSemigroup 0` is empty. -/
instance instIsEmptyZero : IsEmpty (MaxChainSemigroup 0) :=
  ⟨fun x ↦ Fin.elim0 x.val⟩

/-- Every subset of `Fin n` forms a subsemigroup of `MaxChainSemigroup n`, giving a bijection
`Subsemigroup (MaxChainSemigroup n) ≃ Set (Fin n)`. -/
def subsemigroupEquivSet (n : ℕ) : Subsemigroup (MaxChainSemigroup n) ≃ Set (Fin n) where
  toFun S := {i : Fin n | (⟨i⟩ : MaxChainSemigroup n) ∈ S}
  invFun s :=
    { carrier := {x : MaxChainSemigroup n | x.val ∈ s}
      mul_mem' := fun {a b} ha hb ↦ by
        change max a.val b.val ∈ s
        rcases max_choice a.val b.val with h | h <;> rw [h] <;> assumption }
  left_inv S := Subsemigroup.ext fun _ ↦ Iff.rfl
  right_inv s := Set.ext fun _ ↦ Iff.rfl

/-- `MaxChainSemigroup n` has `2 ^ n` subsemigroups for every `n : ℕ`. -/
theorem card_subsemigroup (n : ℕ) : Nat.card (Subsemigroup (MaxChainSemigroup n)) = 2 ^ n := by
  rw [Nat.card_congr (subsemigroupEquivSet n), Nat.card_eq_fintype_card, Fintype.card_set,
    Fintype.card_fin]

end MaxChainSemigroup

/-- `d`-fold coordinatewise-max product semigroup `∏_{i : Fin d} MaxChainSemigroup (k i)`. -/
abbrev PiMaxChainSemigroup {d : ℕ} (k : Fin d → ℕ) : Type :=
  ∀ i : Fin d, MaxChainSemigroup (k i)

/-- The `d`-variable exponential generating series over `ℚ` enumerating max-closed relations
(subsemigroups of `PiMaxChainSemigroup k`):
`[x^k] maxClosedRelationEgf d = #SubSemi(∏_i {0, …, k_i - 1}) / ∏_i k_i!`. -/
noncomputable def maxClosedRelationEgf (d : ℕ) : MvPowerSeries (Fin d) ℚ :=
  fun k ↦ (Nat.card (Subsemigroup (PiMaxChainSemigroup fun i ↦ k i)) : ℚ) /
    ∏ i : Fin d, ((k i).factorial : ℚ)

/-- Definitional unfolding of `Combinatorics.maxClosedRelationEgf`. -/
theorem maxClosedRelationEgf_def (d : ℕ) :
    maxClosedRelationEgf d = fun k ↦
      (Nat.card (Subsemigroup (PiMaxChainSemigroup fun i ↦ k i)) : ℚ) /
        ∏ i : Fin d, ((k i).factorial : ℚ) := by
  rfl

@[simp, grind =]
theorem coeff_maxClosedRelationEgf {d : ℕ} (k : Fin d →₀ ℕ) :
    MvPowerSeries.coeff k (maxClosedRelationEgf d) =
      (Nat.card (Subsemigroup (PiMaxChainSemigroup fun i ↦ k i)) : ℚ) /
        ∏ i : Fin d, ((k i).factorial : ℚ) := by
  rfl

/-- **Max-Closed Relation EGF Rationality Conjecture** (Knuth, *Parades and Poly-Bernoulli
Numbers*, Problem 10): for dimension `d : ℕ`, the `d`-variable exponential generating series
`maxClosedRelationEgf d` of max-closed relations is a rational function of
`e^{x_0}, …, e^{x_{d-1}}` over `ℚ`. -/
def MaxClosedEgfRationalityConjecture (d : ℕ) : Prop :=
  MvPowerSeries.IsExpRational (maxClosedRelationEgf d)

/-- Definitional unfolding of `Combinatorics.MaxClosedEgfRationalityConjecture`. -/
theorem maxClosedEgfRationalityConjecture_def (d : ℕ) :
    MaxClosedEgfRationalityConjecture d = MvPowerSeries.IsExpRational (maxClosedRelationEgf d) := by
  rfl

@[simp, grind =]
theorem maxClosedEgfRationalityConjecture_iff (d : ℕ) :
    MaxClosedEgfRationalityConjecture d ↔ MvPowerSeries.IsExpRational (maxClosedRelationEgf d) := by
  rfl

/-- In dimension `d = 0`, the empty Cartesian product is a singleton semigroup with two
subsemigroups (`∅` and `Set.univ`), so `maxClosedRelationEgf 0 = 2`. -/
@[simp]
theorem maxClosedRelationEgf_zero : maxClosedRelationEgf 0 = 2 := by
  classical
  ext k
  have hk0 : k = 0 := Subsingleton.elim k 0
  subst hk0
  let pt : PiMaxChainSemigroup (fun _ : Fin 0 ↦ 0) := Fin.elim0
  let eqv : Subsemigroup (PiMaxChainSemigroup fun _ : Fin 0 ↦ 0) ≃ Bool :=
    { toFun := fun S ↦ decide (pt ∈ S)
      invFun := fun b ↦
        { carrier := if b then Set.univ else ∅
          mul_mem' := fun {a c} ha _ ↦ by cases b <;> simp at ha ⊢ }
      left_inv := fun S ↦ Subsemigroup.ext fun x ↦ by
        rw [Subsingleton.elim x pt]
        by_cases h : pt ∈ S <;> simp [h]
      right_inv := fun b ↦ by cases b <;> simp }
  rw [coeff_maxClosedRelationEgf]
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have h2 : MvPowerSeries.coeff (0 : Fin 0 →₀ ℕ) (2 : MvPowerSeries (Fin 0) ℚ) = 2 := by
    rw [show (2 : MvPowerSeries (Fin 0) ℚ) = 1 + 1 by norm_num, map_add]
    norm_num
  rw [h2]
  simp

/-- In dimension `d = 1`, `maxClosedRelationEgf 1 = (formalExp (X 0)) ^ 2`. -/
theorem maxClosedRelationEgf_one :
    maxClosedRelationEgf 1 =
      MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ) ^ 2 := by
  have hsq : MvPowerSeries.formalExp (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ) ^ 2 =
      (PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ)).subst (MvPowerSeries.X 0) := by
    have h2 : MvPowerSeries.formalExp
        ((2 : ℚ) • MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ) =
        (PowerSeries.exp ℚ).subst ((2 : ℚ) • MvPowerSeries.X 0) :=
      MvPowerSeries.formalExp_def _
    have hs1 : PowerSeries.HasSubst ((2 : ℚ) • PowerSeries.X : PowerSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by
        rw [← PowerSeries.constantCoeff_eq, two_smul, map_add, PowerSeries.constantCoeff_X,
          add_zero])
    rw [sq, ← MvPowerSeries.formalExp_add (by simp) (by simp), ← two_smul ℚ, h2,
      PowerSeries.rescale_eq_subst]
    symm
    rw [PowerSeries.subst_comp_subst_apply hs1 (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_smul (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 0)]
  ext k
  have hk_prod : (∏ i : Fin 1, ((k i).factorial : ℚ)) = ((k 0).factorial : ℚ) :=
    Fin.prod_univ_one _
  have hsingle : k = Finsupp.single 0 (k 0) :=
    Finsupp.ext fun i ↦ by fin_cases i; simp
  rw [coeff_maxClosedRelationEgf, hk_prod, hsq]
  conv_rhs => rw [hsingle]
  rw [PowerSeries.coeff_subst_single, Finsupp.single_eq_same,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  let eqv : PiMaxChainSemigroup (fun i : Fin 1 ↦ k i) ≃* MaxChainSemigroup (k 0) :=
    MulEquiv.piUnique _
  have hsub : Subsemigroup (PiMaxChainSemigroup fun i : Fin 1 ↦ k i) ≃
      Subsemigroup (MaxChainSemigroup (k 0)) :=
    { toFun := fun S ↦ S.map eqv.toMulHom
      invFun := fun T ↦ T.map eqv.symm.toMulHom
      left_inv := fun S ↦ by ext x; simp
      right_inv := fun T ↦ by ext y; simp }
  rw [Nat.card_congr hsub, MaxChainSemigroup.card_subsemigroup]
  push_cast
  simp [div_eq_mul_inv]

/-- `maxClosedRelationEgf 0` is exponential-rational (`MaxClosedEgfRationalityConjecture 0`). -/
theorem isExpRational_maxClosedRelationEgf_zero :
    MvPowerSeries.IsExpRational (maxClosedRelationEgf 0) := by
  rw [maxClosedRelationEgf_zero]
  exact ⟨2, 1, one_ne_zero, by simp⟩

/-- `maxClosedRelationEgf 1` is exponential-rational (`MaxClosedEgfRationalityConjecture 1`). -/
theorem isExpRational_maxClosedRelationEgf_one :
    MvPowerSeries.IsExpRational (maxClosedRelationEgf 1) := by
  rw [maxClosedRelationEgf_one]
  exact ⟨MvPolynomial.X 0 ^ 2, 1, one_ne_zero, by simp⟩

end Combinatorics

end
