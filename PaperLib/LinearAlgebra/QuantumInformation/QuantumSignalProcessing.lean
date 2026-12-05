module

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Quantum Signal Processing and Parity-Constrained Polynomials

This module formalizes single-qubit Quantum Signal Processing (QSP) over `ℂ[X]` under standard
Lean axioms:

1. **Polynomial conjugation and parity**: `polyConj` (coefficientwise complex conjugation on
   `Polynomial ℂ`) and `HasParity p k` (asserting that all nonzero coefficients of `p` have
   degree congruent to `k` modulo `2`), with full algebraic and evaluation APIs.
2. **Quantum Signal Processing (`exists_qspCircuitMatrix_eq_iff`)**: For the signal unitary
   $U(t) = \begin{pmatrix} t & \sqrt{1-t^2} \\ \sqrt{1-t^2} & -t \end{pmatrix}$ ($|t| \le 1$) and
   phase sequence $\Phi = (\phi_0, \dots, \phi_d) \in \mathbb{R}^{d+1}$,
   $$U_\Phi(t) = (-i)^d e^{i\phi_0 Z} \prod_{j=1}^d \bigl[U(t) e^{i\phi_j Z}\bigr]
     = \begin{pmatrix} p(t) & -q(t)\sqrt{1-t^2} \\ q^*(t)\sqrt{1-t^2} & p^*(t) \end{pmatrix}$$
   for all $t \in [-1, 1]$ if and only if $\deg(p) \le d$, $\deg(q) \le d - 1$ ($q = 0$ when
   $d = 0$), $p$ has parity $d \bmod 2$, $q$ has parity $(d - 1) \bmod 2$, and
   $|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1$ for all $t \in [-1, 1]$.

## Main declarations

- `QuantumInformation.polyConj`, `QuantumInformation.HasParity`.
- `QuantumInformation.qspSignalMatrix`, `QuantumInformation.qspCircuitMatrix`,
  `QuantumInformation.qspPolyPair`, `QuantumInformation.qspTargetMatrix`,
  `QuantumInformation.exists_qspCircuitMatrix_eq_iff`.
-/

public section

open scoped Matrix Kronecker ComplexConjugate

namespace QuantumInformation

/-! ### 1. Polynomial coefficient conjugation and parity -/

section PolynomialParity

/-- Coefficientwise complex conjugation of a complex polynomial:
`polyConj (∑ k, a_k X^k) = ∑ k, conj a_k X^k`. -/
noncomputable def polyConj (p : Polynomial ℂ) : Polynomial ℂ :=
  p.map (starRingEnd ℂ)

/-- Definitional expansion of `polyConj`. -/
lemma polyConj_def (p : Polynomial ℂ) : polyConj p = p.map (starRingEnd ℂ) := by
  rfl

/-- Coefficient evaluation of `polyConj`. -/
@[simp, grind =]
lemma polyConj_coeff (p : Polynomial ℂ) (k : ℕ) :
    (polyConj p).coeff k = star (p.coeff k) := by
  simp [polyConj_def]

@[simp] lemma polyConj_zero : polyConj 0 = 0 := by simp [polyConj_def]

@[simp] lemma polyConj_one : polyConj 1 = 1 := by simp [polyConj_def]

@[simp] lemma polyConj_X : polyConj Polynomial.X = Polynomial.X := by simp [polyConj_def]

@[simp] lemma polyConj_C (c : ℂ) : polyConj (Polynomial.C c) = Polynomial.C (star c) := by
  simp [polyConj_def]

@[simp] lemma polyConj_add (p q : Polynomial ℂ) :
    polyConj (p + q) = polyConj p + polyConj q := by
  simp [polyConj_def]

@[simp] lemma polyConj_sub (p q : Polynomial ℂ) :
    polyConj (p - q) = polyConj p - polyConj q := by
  simp [polyConj_def]

@[simp] lemma polyConj_neg (p : Polynomial ℂ) : polyConj (-p) = -polyConj p := by
  simp [polyConj_def]

@[simp] lemma polyConj_mul (p q : Polynomial ℂ) :
    polyConj (p * q) = polyConj p * polyConj q := by
  simp [polyConj_def]

@[simp] lemma polyConj_pow (p : Polynomial ℂ) (k : ℕ) :
    polyConj (p ^ k) = polyConj p ^ k := by
  simp [polyConj_def]

@[simp] lemma polyConj_smul (c : ℂ) (p : Polynomial ℂ) :
    polyConj (c • p) = star c • polyConj p := by
  ext k
  simp

/-- Evaluating `polyConj p` at a real point `(t : ℂ)` yields `star (p.eval (t : ℂ))`. -/
@[simp]
theorem polyConj_eval_ofReal (p : Polynomial ℂ) (t : ℝ) :
    (polyConj p).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a => simp [polyConj_def]

/-- Predicate asserting that `p : Polynomial ℂ` has parity `k mod 2`: all coefficients of degree
not congruent to `k` modulo `2` vanish. -/
def HasParity (p : Polynomial ℂ) (k : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 ≠ k % 2 → p.coeff n = 0

/-- Unfolding characterization of `HasParity`. -/
lemma hasParity_iff (p : Polynomial ℂ) (k : ℕ) :
    HasParity p k ↔ ∀ n : ℕ, n % 2 ≠ k % 2 → p.coeff n = 0 :=
  Iff.rfl

/-- The zero polynomial has every parity. -/
@[simp]
lemma hasParity_zero (k : ℕ) : HasParity 0 k := by
  intro n _
  simp

/-- A constant polynomial `Polynomial.C c` has even parity (`k % 2 = 0`). -/
lemma hasParity_C (c : ℂ) {k : ℕ} (hk : k % 2 = 0) : HasParity (Polynomial.C c) k := by
  intro n hn
  rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h
    exact absurd hk.symm hn
  · rfl

/-- Sum of polynomials of the same parity has the same parity. -/
lemma hasParity_add {p q : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) (hq : HasParity q k) :
    HasParity (p + q) k := by
  intro n hn
  rw [Polynomial.coeff_add, hp n hn, hq n hn, add_zero]

/-- Difference of polynomials of the same parity has the same parity. -/
lemma hasParity_sub {p q : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) (hq : HasParity q k) :
    HasParity (p - q) k := by
  intro n hn
  rw [Polynomial.coeff_sub, hp n hn, hq n hn, sub_zero]

/-- Scalar multiple of a polynomial preserves parity. -/
lemma hasParity_smul (c : ℂ) {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity (c • p) k := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hp n hn, mul_zero]

/-- Multiplying by `X` shifts parity by `1`. -/
lemma hasParity_X_mul {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity (Polynomial.X * p) (k + 1) := by
  intro n hn
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [Polynomial.coeff_X_mul]
    exact hp m (by omega)

/-- Multiplying by `1 - X^2` preserves parity. -/
lemma hasParity_one_sub_X_sq_mul {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity ((1 - Polynomial.X ^ 2) * p) k := by
  rw [sub_mul, one_mul, sq, mul_assoc]
  refine hasParity_sub hp ?_
  have h1 := hasParity_X_mul (hasParity_X_mul hp)
  intro n hn
  exact h1 n (by omega)

/-- Coefficient conjugation preserves parity. -/
lemma hasParity_polyConj {p : Polynomial ℂ} {k : ℕ} (hp : HasParity p k) :
    HasParity (polyConj p) k := by
  intro n hn
  rw [polyConj_coeff, hp n hn, star_zero]

/-- Parity depends only on `k % 2`. -/
lemma hasParity_of_mod_eq {p : Polynomial ℂ} {k₁ k₂ : ℕ} (hk : k₁ % 2 = k₂ % 2) :
    HasParity p k₁ ↔ HasParity p k₂ := by
  simp [hasParity_iff, hk]

end PolynomialParity

/-! ### 2. Quantum Signal Processing (QSP) theorem -/

section QSPTheorem

/-- QSP signal unitary $U(t) = \begin{pmatrix} t & \sqrt{1-t^2}\\ \sqrt{1-t^2} & -t \end{pmatrix}$
on `Bool`. -/
noncomputable def qspSignalMatrix (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    match a, b with
    | false, false => (t : ℂ)
    | false, true => (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, false => (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, true => -(t : ℂ)

@[simp, grind =] lemma qspSignalMatrix_false_false (t : ℝ) :
    qspSignalMatrix t false false = (t : ℂ) := by rfl

@[simp, grind =] lemma qspSignalMatrix_false_true (t : ℝ) :
    qspSignalMatrix t false true = (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspSignalMatrix_true_false (t : ℝ) :
    qspSignalMatrix t true false = (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspSignalMatrix_true_true (t : ℝ) :
    qspSignalMatrix t true true = -(t : ℂ) := by rfl

private lemma one_sub_sq_nonneg_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ 1 - t ^ 2 := by
  nlinarith [abs_le.mp ht]

private lemma sq_add_sqrt_one_sub_sq {t : ℝ} (ht : |t| ≤ 1) :
    (t : ℂ) * (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Real.mul_self_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)]
  push_cast
  ring

/-- For $|t| \le 1$, `qspSignalMatrix t` is Hermitian and involutive: $U(t)^2 = I_2$. -/
theorem qspSignalMatrix_mul_self {t : ℝ} (ht : |t| ≤ 1) :
    qspSignalMatrix t * qspSignalMatrix t = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspSignalMatrix_false_false,
      qspSignalMatrix_false_true, qspSignalMatrix_true_false, qspSignalMatrix_true_true,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  · linear_combination sq_add_sqrt_one_sub_sq ht
  · ring
  · ring
  · linear_combination sq_add_sqrt_one_sub_sq ht

/-- For $|t| \le 1$, `qspSignalMatrix t` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem qspSignalMatrix_mem_unitaryGroup {t : ℝ} (ht : |t| ≤ 1) :
    qspSignalMatrix t ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hherm : (qspSignalMatrix t)ᴴ = qspSignalMatrix t := by
    ext a b
    cases a <;> cases b <;> simp
  rw [hherm, qspSignalMatrix_mul_self ht]

/-- QSP phase-modulated product matrix
$U_{\Phi_d}(t) = (-i)^d e^{i\phi_0 Z} \prod_{j=1}^d \bigl[U(t) e^{i\phi_j Z}\bigr]$. -/
noncomputable def qspCircuitMatrix : {d : ℕ} → (Fin (d + 1) → ℝ) → ℝ → Matrix Bool Bool ℂ
  | 0, Φ, _ => phaseZBool (Φ 0)
  | d + 1, Φ, t =>
    qspCircuitMatrix (fun j : Fin (d + 1) ↦ Φ j.castSucc) t *
      ((-Complex.I) • (qspSignalMatrix t * phaseZBool (Φ (Fin.last (d + 1)))))

/-- Unfolding equation for `qspCircuitMatrix` at degree `0`. -/
@[simp]
lemma qspCircuitMatrix_zero (Φ : Fin 1 → ℝ) (t : ℝ) :
    qspCircuitMatrix Φ t = phaseZBool (Φ 0) := by
  rfl

/-- Unfolding equation for `qspCircuitMatrix` at degree `d + 1`. -/
lemma qspCircuitMatrix_succ {d : ℕ} (Φ : Fin (d + 2) → ℝ) (t : ℝ) :
    qspCircuitMatrix Φ t =
      qspCircuitMatrix (fun j : Fin (d + 1) ↦ Φ j.castSucc) t *
        ((-Complex.I) • (qspSignalMatrix t * phaseZBool (Φ (Fin.last (d + 1))))) := by
  rfl

/-- For every $|t| \le 1$ and phase vector $\Phi$, `qspCircuitMatrix Φ t` is unitary. -/
theorem qspCircuitMatrix_mem_unitaryGroup {d : ℕ} (Φ : Fin (d + 1) → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    qspCircuitMatrix Φ t ∈ Matrix.unitaryGroup Bool ℂ := by
  induction d with
  | zero => exact phaseZBool_mem_unitaryGroup (Φ 0)
  | succ d ih =>
    rw [qspCircuitMatrix_succ]
    refine Submonoid.mul_mem _ (ih _) ?_
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      star_neg, Complex.star_def, Complex.conj_I, neg_neg, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have hneg : -Complex.I * Complex.I = (1 : ℂ) := by ring_nf; simp
    rw [hneg, one_smul, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp
      (Submonoid.mul_mem _ (qspSignalMatrix_mem_unitaryGroup ht)
        (phaseZBool_mem_unitaryGroup (Φ (Fin.last (d + 1)))))

/-- Target matrix $\begin{pmatrix} p(t) & -q(t)\sqrt{1-t^2}\\ q^*(t)\sqrt{1-t^2} & p^*(t)
\end{pmatrix}$ of a QSP polynomial pair `(p, q)`. -/
noncomputable def qspTargetMatrix (p q : Polynomial ℂ) (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b : Bool ↦
    match a, b with
    | false, false => p.eval (t : ℂ)
    | false, true => -q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, false => (polyConj q).eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)
    | true, true => (polyConj p).eval (t : ℂ)

@[simp, grind =] lemma qspTargetMatrix_false_false (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t false false = p.eval (t : ℂ) := by rfl

@[simp, grind =] lemma qspTargetMatrix_false_true (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t false true = -q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspTargetMatrix_true_false (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t true false =
      (polyConj q).eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) := by rfl

@[simp, grind =] lemma qspTargetMatrix_true_true (p q : Polynomial ℂ) (t : ℝ) :
    qspTargetMatrix p q t true true = (polyConj p).eval (t : ℂ) := by rfl

/-- Canonical QSP polynomial pair `(p, q)` generated recursively by a phase vector
`Φ : Fin (d + 1) → ℝ`. -/
noncomputable def qspPolyPair : {d : ℕ} → (Fin (d + 1) → ℝ) → Polynomial ℂ × Polynomial ℂ
  | 0, Φ => (Polynomial.C (Complex.exp (Complex.I * Φ 0)), 0)
  | d + 1, Φ =>
    let pq := qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)
    let φ := Φ (Fin.last (d + 1))
    ( (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * pq.1) +
        (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * pq.2),
      (Complex.I * Complex.exp (-Complex.I * φ)) • pq.1 +
        (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * pq.2) )

/-- Base-case unfolding equation for `qspPolyPair` at degree `0`. -/
@[simp]
lemma qspPolyPair_zero (Φ : Fin 1 → ℝ) :
    qspPolyPair Φ = (Polynomial.C (Complex.exp (Complex.I * Φ 0)), 0) := by
  rfl

/-- Step unfolding equation for `qspPolyPair` at degree `d + 1`. -/
lemma qspPolyPair_succ {d : ℕ} (Φ : Fin (d + 2) → ℝ) :
    qspPolyPair Φ =
      let pq := qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)
      let φ := Φ (Fin.last (d + 1))
      ( (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * pq.1) +
          (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * pq.2),
        (Complex.I * Complex.exp (-Complex.I * φ)) • pq.1 +
          (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * pq.2) ) := by
  rfl

private lemma qspTargetMatrix_step (p q : Polynomial ℂ) (φ t : ℝ) (ht : |t| ≤ 1) :
    let p' : Polynomial ℂ :=
      (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * p) +
        (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * q)
    let q' : Polynomial ℂ :=
      (Complex.I * Complex.exp (-Complex.I * φ)) • p +
        (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * q)
    qspTargetMatrix p q t * ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) =
      qspTargetMatrix p' q' t := by
  intro p' q'
  have hsqrt : (Real.sqrt (1 - t ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) = 1 - (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)]
    push_cast
    ring
  have hconj1 : star (-Complex.I * Complex.exp (Complex.I * φ)) =
      Complex.I * Complex.exp (-Complex.I * φ) := by
    simp [← Complex.exp_conj]
  have hconj2 : star (Complex.I * Complex.exp (Complex.I * φ)) =
      -Complex.I * Complex.exp (-Complex.I * φ) := by
    simp [← Complex.exp_conj]
  have hconj3 : star (Complex.I * Complex.exp (-Complex.I * φ)) =
      -Complex.I * Complex.exp (Complex.I * φ) := by
    simp [← Complex.exp_conj]
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, smul_eq_mul,
      qspTargetMatrix_false_false, qspTargetMatrix_false_true, qspTargetMatrix_true_false,
      qspTargetMatrix_true_true, qspSignalMatrix_false_false, qspSignalMatrix_false_true,
      qspSignalMatrix_true_false, qspSignalMatrix_true_true, phaseZBool_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, p', q', Polynomial.smul_eq_C_mul,
      polyConj_add, polyConj_mul, polyConj_sub, polyConj_one, polyConj_C, polyConj_X, polyConj_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, hconj1, hconj2, hconj3]
  · linear_combination (q.eval (t : ℂ) * (Complex.I * Complex.exp (Complex.I * φ))) * hsqrt
  · ring
  · ring
  · linear_combination
      ((polyConj q).eval (t : ℂ) * (-Complex.I * Complex.exp (-Complex.I * φ))) * hsqrt

/-- Exact realization of `qspCircuitMatrix Φ t` as
`qspTargetMatrix (qspPolyPair Φ).1 (qspPolyPair Φ).2 t` for all $t \in [-1, 1]$. -/
theorem qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair {d : ℕ} (Φ : Fin (d + 1) → ℝ)
    {t : ℝ} (ht : |t| ≤ 1) :
    qspCircuitMatrix Φ t = qspTargetMatrix (qspPolyPair Φ).1 (qspPolyPair Φ).2 t := by
  induction d with
  | zero =>
    ext a b
    cases a <;> cases b <;> simp [← Complex.exp_conj]
  | succ d ih =>
    rw [qspCircuitMatrix_succ, ih (fun j : Fin (d + 1) ↦ Φ j.castSucc)]
    exact qspTargetMatrix_step _ _ (Φ (Fin.last (d + 1))) t ht

private lemma natDegree_X_mul_le' (r : Polynomial ℂ) :
    (Polynomial.X * r).natDegree ≤ r.natDegree + 1 :=
  Polynomial.natDegree_mul_le.trans (by simp [Nat.add_comm])

private lemma mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma qspPolyPair_props {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    (qspPolyPair Φ).1.natDegree ≤ d ∧
      (d = 0 → (qspPolyPair Φ).2 = 0) ∧
      (0 < d → (qspPolyPair Φ).2.natDegree ≤ d - 1 ∧ HasParity (qspPolyPair Φ).2 (d - 1)) ∧
      HasParity (qspPolyPair Φ).1 d := by
  induction d with
  | zero =>
    refine ⟨by simp [qspPolyPair_zero], fun _ ↦ rfl, fun h ↦ absurd h (by omega),
      hasParity_C _ (by omega)⟩
  | succ d ih =>
    obtain ⟨hpdeg, hq0, hqdeg, hppar⟩ := ih (fun j : Fin (d + 1) ↦ Φ j.castSucc)
    set p := (qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)).1 with hp_def
    set q := (qspPolyPair (fun j : Fin (d + 1) ↦ Φ j.castSucc)).2 with hq_def
    refine ⟨?_, fun h ↦ absurd h (by omega), fun _ ↦ ⟨?_, ?_⟩, ?_⟩
    · have h1 : (Polynomial.X * p).natDegree ≤ d + 1 :=
        (natDegree_X_mul_le' p).trans (by omega)
      have h2 : ((1 - Polynomial.X ^ 2) * q).natDegree ≤ d + 1 := by
        rcases eq_or_ne q 0 with hqzero | hqne
        · rw [hqzero]
          simp
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have hdeg12 : (1 - Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := by compute_degree!
          cases d with
          | zero => exact absurd (hq0 rfl) hqne
          | succ d' =>
            have hqd := (hqdeg (by omega)).1
            omega
      rw [qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans h1)
        ((Polynomial.natDegree_smul_le _ _).trans h2))
    · rw [Nat.add_sub_cancel, qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      have h2 : (Polynomial.X * q).natDegree ≤ d := by
        cases d with
        | zero =>
          rw [hq0 rfl]
          simp
        | succ d' =>
          exact (natDegree_X_mul_le' q).trans (by have := (hqdeg (by omega)).1; omega)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans hpdeg)
        ((Polynomial.natDegree_smul_le _ _).trans h2))
    · rw [Nat.add_sub_cancel, qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      refine hasParity_add (hasParity_smul _ hppar) (hasParity_smul _ ?_)
      cases d with
      | zero =>
        rw [hq0 rfl, mul_zero]
        exact hasParity_zero _
      | succ d' =>
        have hqp := (hqdeg (by omega)).2
        exact (hasParity_of_mod_eq (by omega)).mp (hasParity_X_mul hqp)
    · rw [qspPolyPair_succ]
      dsimp only
      rw [← hp_def, ← hq_def]
      refine hasParity_add (hasParity_smul _ (hasParity_X_mul hppar)) (hasParity_smul _ ?_)
      cases d with
      | zero =>
        rw [hq0 rfl, mul_zero]
        exact hasParity_zero _
      | succ d' =>
        have hqp := (hqdeg (by omega)).2
        exact (hasParity_of_mod_eq (by omega)).mp (hasParity_one_sub_X_sq_mul hqp)

private lemma normSq_add_from_unitary {p q : Polynomial ℂ} {t : ℝ} (ht : |t| ≤ 1)
    (hU : qspTargetMatrix p q t ∈ Matrix.unitaryGroup Bool ℂ) :
    ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  have h00 := congrFun (congrFun hU false) false
  rw [Matrix.mul_apply, Fintype.sum_bool] at h00
  simp only [Matrix.conjTranspose_apply, qspTargetMatrix_false_false, qspTargetMatrix_false_true,
    Matrix.one_apply, ↓reduceIte] at h00
  have hterm2 : (-q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)) *
      star (-q.eval (t : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ)) =
      ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) ^ 2 * (q.eval (t : ℂ) * star (q.eval (t : ℂ))) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, map_neg]
    ring
  rw [hterm2, mul_star_self_eq, mul_star_self_eq] at h00
  have hsq : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)
  have hre : ‖p.eval (t : ℂ)‖ ^ 2 + (Real.sqrt (1 - t ^ 2)) ^ 2 * ‖q.eval (t : ℂ)‖ ^ 2 = 1 := by
    exact_mod_cast (by simpa [add_comm] using h00 :
      ((‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) +
        ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) ^ 2 * ((‖q.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1)
  rwa [hsq] at hre

private lemma polynomial_eq_of_eval_ofReal_eq_on_Icc {f g : Polynomial ℂ}
    (h : ∀ t : ℝ, |t| ≤ 1 → f.eval (t : ℂ) = g.eval (t : ℂ)) : f = g := by
  have hset : {z : ℂ | ∃ t : ℝ, |t| ≤ 1 ∧ z = (t : ℂ)} =
      Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
    ext z
    simp [abs_le, eq_comm]
  have hinf : Set.Infinite {z : ℂ | ∃ t : ℝ, |t| ≤ 1 ∧ z = (t : ℂ)} := by
    rw [hset]
    exact Set.Infinite.image (fun a _ b _ hab ↦ Complex.ofReal_injective hab)
      (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
  have heq : f - g = 0 := Polynomial.eq_zero_of_infinite_isRoot (f - g) <| by
    refine hinf.mono ?_
    rintro z ⟨t, ht, rfl⟩
    simp [Polynomial.IsRoot, h t ht]
  exact sub_eq_zero.mp heq

private lemma leading_norm_eq_of_qsp_unitary {d : ℕ} (hd : 0 < d) {p q : Polynomial ℂ}
    (hpdeg : p.natDegree ≤ d) (hqdeg : q.natDegree ≤ d - 1)
    (hnorm : ∀ t : ℝ, |t| ≤ 1 →
      ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) :
    ‖p.coeff d‖ = ‖q.coeff (d - 1)‖ := by
  let R : Polynomial ℂ := p * polyConj p + (1 - Polynomial.X ^ 2) * (q * polyConj q) - 1
  have hR0 : R = 0 := by
    refine polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ ?_
    have hn : (‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 : ℝ) = (1 : ℝ) :=
      hnorm t ht
    have hC : ((‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) +
        (1 - (t : ℂ) ^ 2) * ((‖q.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hn
    rw [← mul_star_self_eq, ← mul_star_self_eq] at hC
    simp only [R, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
      polyConj_eval_ofReal]
    linear_combination hC
  have hcoeff : R.coeff (2 * d) = 0 := by rw [hR0, Polynomial.coeff_zero]
  have hp2d : (p * polyConj p).coeff (2 * d) = p.coeff d * star (p.coeff d) := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d) ?_
      (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.two_mul d).symm) h), polyConj_coeff]
    rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hne' : a ≠ d ∨ b ≠ d := not_and_or.mp (Prod.ext_iff.not.mp hne)
    have hor : d < a ∨ d < b := by omega
    rcases hor with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg ha), zero_mul]
    · rw [polyConj_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hb),
        star_zero, mul_zero]
  have hq2d : ((1 - Polynomial.X ^ 2) * (q * polyConj q)).coeff (2 * d) =
      -(q.coeff (d - 1) * star (q.coeff (d - 1))) := by
    have hcq : (polyConj q).natDegree ≤ d - 1 := (Polynomial.natDegree_map_le).trans hqdeg
    have hdegq : (q * polyConj q).natDegree ≤ 2 * (d - 1) :=
      Polynomial.natDegree_mul_le.trans (by omega)
    rw [sub_mul, one_mul, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_sub, neg_inj]
    have hidx : 2 * d = 2 + 2 * (d - 1) := by omega
    have h1 : 2 + 2 * (d - 1) = (1 + 2 * (d - 1)) + 1 := by omega
    have h2 : 1 + 2 * (d - 1) = 2 * (d - 1) + 1 := by omega
    rw [hidx, sq, mul_assoc, h1, Polynomial.coeff_X_mul, h2, Polynomial.coeff_X_mul,
      Polynomial.coeff_mul, Finset.sum_eq_single (d - 1, d - 1) ?_
        (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.two_mul (d - 1)).symm) h),
      polyConj_coeff]
    rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hne' : a ≠ d - 1 ∨ b ≠ d - 1 := not_and_or.mp (Prod.ext_iff.not.mp hne)
    have hor : d - 1 < a ∨ d - 1 < b := by omega
    rcases hor with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqdeg ha), zero_mul]
    · rw [polyConj_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqdeg hb),
        star_zero, mul_zero]
  have h12d : (1 : Polynomial ℂ).coeff (2 * d) = 0 := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · omega
    · rfl
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_add, hp2d, hq2d, h12d, sub_zero] at hcoeff
  have hns : ‖p.coeff d‖ ^ 2 = ‖q.coeff (d - 1)‖ ^ 2 := by
    rw [← Complex.ofReal_inj, ← mul_star_self_eq, ← mul_star_self_eq]
    linear_combination hcoeff
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hns

private lemma exp_I_mul_arg_eq {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * z.arg) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

private lemma qsp_backward_aux :
    ∀ d : ℕ, ∀ p q : Polynomial ℂ,
      p.natDegree ≤ d →
      (d = 0 → q = 0) →
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) →
      HasParity p d →
      (∀ t : ℝ, |t| ≤ 1 → ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) →
      ∃ Φ : Fin (d + 1) → ℝ, ∀ t : ℝ, |t| ≤ 1 → qspCircuitMatrix Φ t = qspTargetMatrix p q t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p q hpdeg hq0 hqdeg hppar hnorm
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain rfl := hq0 rfl
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hpdeg)
      have hc1 : ‖c‖ = 1 := by
        have h0 : ‖c‖ ^ 2 = 1 := by simpa using hnorm 0 (by norm_num)
        nlinarith [norm_nonneg c]
      have hconj_exp : Complex.exp (-(Complex.I * c.arg)) = star c := by
        calc
          Complex.exp (-(Complex.I * c.arg))
              = Complex.exp (star (Complex.I * (c.arg : ℂ))) := by simp
          _ = star (Complex.exp (Complex.I * (c.arg : ℂ))) := Complex.exp_conj _
          _ = star c := by rw [exp_I_mul_arg_eq hc1]
      refine ⟨fun _ ↦ Complex.arg c, fun t _ ↦ ?_⟩
      ext a b
      cases a <;> cases b <;>
        simp [exp_I_mul_arg_eq hc1, hconj_exp]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      obtain ⟨hqdeg', hqpar⟩ := hqdeg hdpos
      by_cases hpd0 : p.coeff d = 0
      · have hqd0 : q.coeff (d - 1) = 0 := by
          have hln := leading_norm_eq_of_qsp_unitary hdpos hpdeg hqdeg' hnorm
          rw [hpd0, norm_zero, eq_comm, norm_eq_zero] at hln
          exact hln
        rcases eq_or_ne d 1 with rfl | hd1
        · have hp0 : p = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
            rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
            · obtain rfl : n = 0 := by omega
              exact hppar 0 (by omega)
            · exact hpd0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hn)
          have hq0' : q = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
            rcases eq_or_ne n 0 with rfl | hn
            · exact hqd0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hqdeg' (by omega))
          have hcontra := hnorm 0 (by norm_num)
          simp [hp0, hq0'] at hcontra
        · have hd2 : 2 ≤ d := by omega
          have hpdeg2 : p.natDegree ≤ d - 2 :=
            Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
              rcases eq_or_ne n d with rfl | hnd
              · exact hpd0
              · rcases eq_or_ne n (d - 1) with rfl | hnd1
                · exact hppar (d - 1) (by omega)
                · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hqdeg2 : (d - 2 = 0 → q = 0) ∧
              (0 < d - 2 → q.natDegree ≤ d - 3 ∧ HasParity q (d - 3)) := by
            refine ⟨fun hd20 ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ ?_,
              fun hd2pos ↦ ⟨?_, ?_⟩⟩
            · have hd_eq : d = 2 := by omega
              subst hd_eq
              rcases eq_or_ne n 0 with rfl | hn0
              · exact hqpar 0 (by omega)
              · rcases eq_or_ne n 1 with rfl | hn1
                · exact hqd0
                · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
                rcases eq_or_ne n (d - 1) with rfl | hnd1
                · exact hqd0
                · rcases eq_or_ne n (d - 2) with rfl | hnd2
                  · exact hqpar (d - 2) (by omega)
                  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            · exact (hasParity_of_mod_eq (by omega)).mp hqpar
          obtain ⟨Ψ, hΨ⟩ := ih (d - 2) (by omega) p q hpdeg2 hqdeg2.1 hqdeg2.2
            ((hasParity_of_mod_eq (by omega)).mp hppar) hnorm
          let Φ : Fin (d + 1) → ℝ := fun j ↦
            if h : (j : ℕ) ≤ d - 2 then Ψ ⟨j, by omega⟩
            else if (j : ℕ) = d - 1 then 0 else Real.pi
          refine ⟨Φ, fun t ht ↦ ?_⟩
          have hstep2 :
              qspCircuitMatrix Φ t =
                qspCircuitMatrix Ψ t *
                  ((-Complex.I) • (qspSignalMatrix t * phaseZBool 0)) *
                  ((-Complex.I) • (qspSignalMatrix t * phaseZBool Real.pi)) := by
            obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
            have hprefix0 : (fun j : Fin (m + 1) ↦ Φ j.castSucc.castSucc) = Ψ := by
              ext j
              have hj : (j : ℕ) ≤ m := by omega
              simp [Φ, hj]
            have hlast1 : Φ (Fin.last (m + 2)) = Real.pi := by simp [Φ]
            have hlast0 : Φ (Fin.last (m + 1)).castSucc = 0 := by simp [Φ]
            rw [qspCircuitMatrix_succ Φ t,
              qspCircuitMatrix_succ (fun j : Fin (m + 2) ↦ Φ j.castSucc) t,
              hprefix0, hlast0, hlast1]
          have hcancel :
              ((-Complex.I) • (qspSignalMatrix t * phaseZBool 0)) *
                ((-Complex.I) • (qspSignalMatrix t * phaseZBool Real.pi)) = 1 := by
            have hp0 : phaseZBool 0 = 1 := by ext a b; cases a <;> cases b <;> simp
            have hppi : phaseZBool Real.pi = (-1 : Matrix Bool Bool ℂ) := by
              ext a b
              cases a <;> cases b <;>
                simp [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
            rw [hp0, hppi, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one,
              smul_neg, ← neg_smul, neg_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
              qspSignalMatrix_mul_self ht]
            have hI : Complex.I * -Complex.I = (1 : ℂ) := by ring_nf; simp
            rw [hI, one_smul]
          rw [hstep2, Matrix.mul_assoc, hcancel, Matrix.mul_one, hΨ t ht]
      · have hqd0 : q.coeff (d - 1) ≠ 0 := by
          intro hqzero
          have hln := leading_norm_eq_of_qsp_unitary hdpos hpdeg hqdeg' hnorm
          rw [hqzero, norm_zero, norm_eq_zero] at hln
          exact hpd0 hln
        have hnorm_eq := leading_norm_eq_of_qsp_unitary hdpos hpdeg hqdeg' hnorm
        let z : ℂ := -(p.coeff d / q.coeff (d - 1))
        have hz1 : ‖z‖ = 1 := by
          simp [z, hnorm_eq, div_self (norm_ne_zero_iff.mpr hqd0)]
        let φ : ℝ := Complex.arg z / 2
        have hexp2 : Complex.exp (2 * Complex.I * φ) = z := by
          have h2 : (2 * Complex.I * (φ : ℂ)) = Complex.I * Complex.arg z := by
            simp only [φ]
            push_cast
            ring
          rw [h2, exp_I_mul_arg_eq hz1]
        have hlead_cancel :
            Complex.exp (-Complex.I * φ) * p.coeff d +
              Complex.exp (Complex.I * φ) * q.coeff (d - 1) = 0 := by
          have hexp_split : Complex.exp (Complex.I * φ) =
              Complex.exp (-Complex.I * φ) * Complex.exp (2 * Complex.I * φ) := by
            rw [← Complex.exp_add]
            ring_nf
          rw [hexp_split, hexp2]
          simp only [z]
          field_simp [hqd0]
          ring
        let q' : Polynomial ℂ :=
          (-Complex.I * Complex.exp (-Complex.I * φ)) • p +
            (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * q)
        let p' : Polynomial ℂ :=
          -(Polynomial.X * q') + (-Complex.I * Complex.exp (Complex.I * φ)) • q
        have hq'deg : (d - 1 = 0 → q' = 0) ∧
            (0 < d - 1 → q'.natDegree ≤ d - 2 ∧ HasParity q' (d - 2)) := by
          have hq'coeff : ∀ n : ℕ, d - 1 ≤ n → q'.coeff n = 0 := by
            intro n hn
            rcases eq_or_ne n d with rfl | hnd
            · have hxq : (Polynomial.X * q).coeff n = q.coeff (n - 1) := by
                obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                simp [Polynomial.coeff_X_mul]
              simp only [q', Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
                hxq]
              linear_combination (-Complex.I) * hlead_cancel
            · rcases eq_or_ne n (d - 1) with rfl | hnd1
              · simp only [q', Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
                have hp_even := hppar (d - 1) (by omega)
                have hxq_even : (Polynomial.X * q).coeff (d - 1) = 0 := by
                  cases hm : d - 1 with
                  | zero => simp
                  | succ m =>
                    rw [Polynomial.coeff_X_mul]
                    exact hqpar m (by omega)
                rw [hp_even, hxq_even, mul_zero, mul_zero, add_zero]
              · have hgt : d < n := by omega
                have h1 : p.coeff n = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hgt)
                have h2 : (Polynomial.X * q).coeff n = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt
                    (lt_of_le_of_lt ((natDegree_X_mul_le' q).trans (by omega)) hgt)
                simp [q', h1, h2]
          refine ⟨fun hd10 ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ hq'coeff n (by omega),
            fun hd1pos ↦ ⟨?_, ?_⟩⟩
          · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ hq'coeff n (by omega)
          · refine hasParity_add (hasParity_smul _ ((hasParity_of_mod_eq (by omega)).mp hppar))
              (hasParity_smul _ ((hasParity_of_mod_eq (by omega)).mp (hasParity_X_mul hqpar)))
        have hp'deg : p'.natDegree ≤ d - 1 := by
          have h1 : (Polynomial.X * q').natDegree ≤ d - 1 := by
            cases hm : d - 1 with
            | zero =>
              have hqz : q' = 0 := hq'deg.1 hm
              rw [hqz]
              simp
            | succ m =>
              exact (natDegree_X_mul_le' q').trans
                (by have := (hq'deg.2 (by omega)).1; omega)
          exact (Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_neg _).le.trans h1)
            ((Polynomial.natDegree_smul_le _ _).trans hqdeg'))
        have hp'par : HasParity p' (d - 1) := by
          refine hasParity_add ?_ (hasParity_smul _ hqpar)
          intro n hn
          rw [Polynomial.coeff_neg]
          cases hm : d - 1 with
          | zero =>
            have hqz : q' = 0 := hq'deg.1 hm
            rw [hqz]
            simp
          | succ m =>
            have h1 := hasParity_X_mul (hq'deg.2 (by omega)).2
            rw [neg_eq_zero]
            exact h1 n (by omega)
        have hstep_poly : ∀ t : ℝ, |t| ≤ 1 →
            qspTargetMatrix p' q' t * ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) =
              qspTargetMatrix p q t := by
          intro t ht
          have hst := qspTargetMatrix_step p' q' φ t ht
          have hp_eq :
              (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * p') +
                (Complex.I * Complex.exp (Complex.I * φ)) • ((1 - Polynomial.X ^ 2) * q') = p := by
            have hcc : (-Complex.I * Complex.exp (Complex.I * φ)) *
                (-Complex.I * Complex.exp (-Complex.I * φ)) = (-1 : ℂ) := by
              calc
                (-Complex.I * Complex.exp (Complex.I * φ)) *
                    (-Complex.I * Complex.exp (-Complex.I * φ))
                    = (-Complex.I * -Complex.I) *
                        (Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ)) := by ring
                _ = (-1 : ℂ) * 1 := by
                      rw [← Complex.exp_add]
                      simp [mul_comm]
                _ = -1 := by ring
            ext k
            have hid : Polynomial.X * p' - (1 - Polynomial.X ^ 2) * q' =
                -q' + (-Complex.I * Complex.exp (Complex.I * φ)) • (Polynomial.X * q) := by
              dsimp only [p']
              rw [mul_add, mul_neg, sub_mul, one_mul, ← mul_assoc, ← sq, Algebra.smul_def,
                Algebra.smul_def, ← mul_assoc, mul_comm Polynomial.X (algebraMap ℂ _ _), mul_assoc]
              abel
            have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff k) hid
            simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
              AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hc
            simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
            calc
              (-Complex.I * Complex.exp (Complex.I * φ)) * (Polynomial.X * p').coeff k +
                  (Complex.I * Complex.exp (Complex.I * φ)) * ((1 - Polynomial.X ^ 2) * q').coeff k
                  = (-Complex.I * Complex.exp (Complex.I * φ)) *
                      ((Polynomial.X * p').coeff k - ((1 - Polynomial.X ^ 2) * q').coeff k) := by
                    ring
              _ = (-Complex.I * Complex.exp (Complex.I * φ)) *
                    (-q'.coeff k +
                      (-Complex.I * Complex.exp (Complex.I * φ)) * (Polynomial.X * q).coeff k) := by
                  rw [hc]
              _ = -((-Complex.I * Complex.exp (Complex.I * φ)) *
                    (-Complex.I * Complex.exp (-Complex.I * φ))) * p.coeff k := by
                  simp only [q', Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
                    smul_eq_mul]
                  ring
              _ = p.coeff k := by rw [hcc]; ring
          have hq_eq :
              (Complex.I * Complex.exp (-Complex.I * φ)) • p' +
                (Complex.I * Complex.exp (-Complex.I * φ)) • (Polynomial.X * q') = q := by
            have hcc : (Complex.I * Complex.exp (-Complex.I * φ)) *
                (-Complex.I * Complex.exp (Complex.I * φ)) = (1 : ℂ) := by
              calc
                (Complex.I * Complex.exp (-Complex.I * φ)) *
                    (-Complex.I * Complex.exp (Complex.I * φ))
                    = (Complex.I * -Complex.I) *
                        (Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * φ)) := by ring
                _ = (1 : ℂ) * 1 := by
                      rw [← Complex.exp_add]
                      simp
                _ = 1 := by ring
            dsimp only [p']
            rw [smul_add, smul_neg, neg_add_cancel_comm, smul_smul, hcc, one_smul]
          dsimp only at hst
          rw [hp_eq, hq_eq] at hst
          exact hst
        have hnorm' : ∀ t : ℝ, |t| ≤ 1 →
            ‖p'.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q'.eval (t : ℂ)‖ ^ 2 = 1 := by
          intro t ht
          refine normSq_add_from_unitary ht ?_
          have hstep := hstep_poly t ht
          have hgate : ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) ∈
              Matrix.unitaryGroup Bool ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
              Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            have hneg : Complex.I * -Complex.I = (1 : ℂ) := by ring_nf; simp
            rw [hneg, one_smul, ← Matrix.star_eq_conjTranspose]
            exact Matrix.mem_unitaryGroup_iff.mp
              (Submonoid.mul_mem _ (qspSignalMatrix_mem_unitaryGroup ht)
                (phaseZBool_mem_unitaryGroup φ))
          have hU_orig : qspTargetMatrix p q t ∈ Matrix.unitaryGroup Bool ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
            have hp_norm := mul_star_self_eq (p.eval (t : ℂ))
            have hq_norm := mul_star_self_eq (q.eval (t : ℂ))
            have hr_sq : (Real.sqrt (1 - t ^ 2) : ℂ) * (Real.sqrt (1 - t ^ 2) : ℂ) =
                ((1 - t ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_sub_sq_nonneg_of_abs_le_one ht)]
            have hr_star : star (Real.sqrt (1 - t ^ 2) : ℂ) = (Real.sqrt (1 - t ^ 2) : ℂ) := by
              simp
            have hnC : ((‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) +
                ((1 - t ^ 2 : ℝ) : ℂ) * ((‖q.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
              exact_mod_cast hnorm t ht
            ext a b
            cases a <;> cases b <;>
              simp only [Matrix.mul_apply, Fintype.sum_bool, qspTargetMatrix_false_false,
                qspTargetMatrix_false_true, qspTargetMatrix_true_false, qspTargetMatrix_true_true,
                Matrix.conjTranspose_apply, Matrix.one_apply, Bool.false_eq_true,
                Bool.true_eq_false, ↓reduceIte, polyConj_eval_ofReal, star_mul, star_neg,
                star_star, hr_star]
            · linear_combination hp_norm + ((1 - t ^ 2 : ℝ) : ℂ) * hq_norm +
                (q.eval (t : ℂ) * star (q.eval (t : ℂ))) * hr_sq + hnC
            · ring
            · ring
            · linear_combination hp_norm + ((1 - t ^ 2 : ℝ) : ℂ) * hq_norm +
                (q.eval (t : ℂ) * star (q.eval (t : ℂ))) * hr_sq + hnC
          have hgate_star : star ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) ∈
              Matrix.unitaryGroup Bool ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, star_star]
            exact Matrix.mem_unitaryGroup_iff'.mp hgate
          have hinv := Submonoid.mul_mem _ hU_orig hgate_star
          have hprod_eq :
              qspTargetMatrix p q t * star ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) =
                qspTargetMatrix p' q' t := by
            rw [← hstep, Matrix.mul_assoc]
            have hmulstar :
                ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) *
                  star ((-Complex.I) • (qspSignalMatrix t * phaseZBool φ)) = 1 :=
              Matrix.mem_unitaryGroup_iff.mp hgate
            rw [hmulstar, Matrix.mul_one]
          rwa [← hprod_eq]
        obtain ⟨Ψ, hΨ⟩ := ih (d - 1) (by omega) p' q' hp'deg hq'deg.1 hq'deg.2 hp'par hnorm'
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        let Φ : Fin (m + 2) → ℝ := Fin.snoc Ψ φ
        refine ⟨Φ, fun t ht ↦ ?_⟩
        rw [qspCircuitMatrix_succ]
        have hprefix : (fun j : Fin (m + 1) ↦ Φ j.castSucc) = Ψ := by
          ext j
          simp [Φ, Fin.snoc_castSucc]
        have hlast : Φ (Fin.last (m + 1)) = φ := by
          simp [Φ, Fin.snoc_last]
        rw [hprefix, hlast, hΨ t ht, hstep_poly t ht]

private lemma continuous_poly_eval_ofReal (f : Polynomial ℂ) :
    Continuous fun s : ℝ ↦ f.eval (s : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial]
    exact continuous_const.mul (Complex.continuous_ofReal.pow n)

private lemma polynomial_eval_ofReal_zero_of_open {f : Polynomial ℂ}
    (hopen : ∀ s : ℝ, |s| < 1 → f.eval (s : ℂ) = 0) :
    ∀ t : ℝ, |t| ≤ 1 → f.eval (t : ℂ) = 0 := by
  intro t ht
  have hcont : Continuous fun s : ℝ ↦ f.eval (s : ℂ) := continuous_poly_eval_ofReal f
  by_cases ht1 : |t| = 1
  · rcases eq_or_eq_neg_of_abs_eq ht1 with rfl | rfl
    · have hlim : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (f.eval (1 : ℂ))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), f.eval (s : ℂ) = 0 := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with s hs
        exact hopen s (abs_lt.mpr hs)
      have h0 : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds 0) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      simpa using tendsto_nhds_unique hlim h0
    · have hlim : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds (f.eval ((-1 : ℝ) : ℂ))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ s : ℝ in nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ)), f.eval (s : ℂ) = 0 := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with s hs
        exact hopen s (abs_lt.mpr hs)
      have h0 : Filter.Tendsto (fun s : ℝ ↦ f.eval (s : ℂ))
          (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds 0) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      exact tendsto_nhds_unique hlim h0
  · exact hopen t (lt_of_le_of_ne ht ht1)

private lemma qspTargetMatrix_inj_on_Icc {d : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℂ}
    (hq₁0 : d = 0 → q₁ = 0) (hq₂0 : d = 0 → q₂ = 0)
    (h : ∀ t : ℝ, |t| ≤ 1 → qspTargetMatrix p₁ q₁ t = qspTargetMatrix p₂ q₂ t) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hp_eq : p₁ = p₂ := polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ by
    have h1 := congrFun (congrFun (h t ht) false) false
    simpa using h1
  refine ⟨hp_eq, ?_⟩
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [hq₁0 rfl, hq₂0 rfl]
  · refine polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ ?_
    have hopen : ∀ s : ℝ, |s| < 1 → (q₁ - q₂).eval (s : ℂ) = 0 := fun s hs ↦ by
      have hsqpos : 0 < Real.sqrt (1 - s ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hs])
      have h1 : q₁.eval (s : ℂ) = q₂.eval (s : ℂ) ∨ Real.sqrt (1 - s ^ 2) = 0 := by
        simpa using congrFun (congrFun (h s (le_of_lt hs)) false) true
      rcases h1 with hq' | hsr
      · simp [hq']
      · exact absurd hsr hsqpos.ne'
    simpa [sub_eq_zero] using polynomial_eval_ofReal_zero_of_open hopen t ht

/-- **Quantum Signal Processing (QSP) Theorem**:
There exists a phase sequence $\Phi = (\phi_0, \dots, \phi_d) \in \mathbb{R}^{d+1}$ realizing
$$(-i)^d e^{i\phi_0 Z} \prod_{j=1}^d \bigl[U(t) e^{i\phi_j Z}\bigr]
  = \begin{pmatrix} p(t) & -q(t)\sqrt{1-t^2}\\ q^*(t)\sqrt{1-t^2} & p^*(t) \end{pmatrix}$$
for all $t \in [-1, 1]$ if and only if $p, q \in \mathbb{C}[X]$ satisfy:
1. $\deg(p) \le d$ and $\deg(q) \le d - 1$ (interpreted as $q = 0$ when $d = 0$);
2. $p$ has parity $d \bmod 2$ and $q$ has parity $(d - 1) \bmod 2$;
3. $|p(t)|^2 + (1 - t^2)|q(t)|^2 = 1$ for all $t \in [-1, 1]$. -/
theorem exists_qspCircuitMatrix_eq_iff (d : ℕ) (p q : Polynomial ℂ) :
    (∃ Φ : Fin (d + 1) → ℝ, ∀ t : ℝ, |t| ≤ 1 → qspCircuitMatrix Φ t = qspTargetMatrix p q t) ↔
      p.natDegree ≤ d ∧
      (d = 0 → q = 0) ∧
      (0 < d → q.natDegree ≤ d - 1 ∧ HasParity q (d - 1)) ∧
      HasParity p d ∧
      (∀ t : ℝ, |t| ≤ 1 →
        ‖p.eval (t : ℂ)‖ ^ 2 + (1 - t ^ 2) * ‖q.eval (t : ℂ)‖ ^ 2 = 1) := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨hpdeg, hq0, hqdeg, hppar⟩ := qspPolyPair_props Φ
    have hpq_eq : p = (qspPolyPair Φ).1 ∧ q = (qspPolyPair Φ).2 := by
      rcases eq_or_ne d 0 with rfl | hd0
      · have hp_eq : p = (qspPolyPair Φ).1 := polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ by
          have h1 := congrFun (congrFun (hΦ t ht) false) false
          have h2 := congrFun (congrFun
            (qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ ht) false) false
          simpa using h1.symm.trans h2
        have hq_eq : q = 0 := polynomial_eq_of_eval_ofReal_eq_on_Icc fun t ht ↦ by
          have hopen : ∀ s : ℝ, |s| < 1 → q.eval (s : ℂ) = 0 := fun s hs ↦ by
            have h1 := congrFun (congrFun (hΦ s (le_of_lt hs)) false) true
            have h2 := congrFun (congrFun
              (qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ (le_of_lt hs)) false) true
            have hsqpos : 0 < Real.sqrt (1 - s ^ 2) :=
              Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hs])
            have hmul : -q.eval (s : ℂ) * (Real.sqrt (1 - s ^ 2) : ℂ) = 0 := by
              simpa [hq0 rfl] using h1.symm.trans h2
            rcases mul_eq_zero.mp hmul with hq' | hsr
            · exact neg_eq_zero.mp hq'
            · exact absurd (Complex.ofReal_injective hsr) hsqpos.ne'
          simpa using polynomial_eval_ofReal_zero_of_open hopen t ht
        exact ⟨hp_eq, hq_eq.trans (hq0 rfl).symm⟩
      · refine qspTargetMatrix_inj_on_Icc (fun h ↦ absurd h hd0) (fun h ↦ absurd h hd0)
          fun t ht ↦ (hΦ t ht).symm.trans (qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ ht)
    rw [hpq_eq.1, hpq_eq.2]
    refine ⟨hpdeg, hq0, hqdeg, hppar, fun t ht ↦ ?_⟩
    refine normSq_add_from_unitary ht ?_
    rw [← qspCircuitMatrix_eq_qspTargetMatrix_qspPolyPair Φ ht]
    exact qspCircuitMatrix_mem_unitaryGroup Φ ht
  · rintro ⟨hpdeg, hq0, hqdeg, hppar, hnorm⟩
    exact qsp_backward_aux d p q hpdeg hq0 hqdeg hppar hnorm

end QSPTheorem

end QuantumInformation
