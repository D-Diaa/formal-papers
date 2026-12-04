module

public import PaperLib.FieldTheory.DifferentialGalois.UniversalCoordinate
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.MvPolynomial.Equiv

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Differential Polynomials and Blum's Axioms for Differentially Closed Fields

This module develops differential polynomial evaluation, the separant chain-rule identity, and
Blum's axioms for differentially closed fields:

1. **Differential polynomial evaluation** (`PaperLib.Derivation.evalDiffPoly`): evaluation of
   `P : MvPolynomial (Fin n) K` at `a : K` via jet iterates `i ↦ D^[i.1] a`, algebraic evaluation
   lemmas, naturality along differential ring homomorphisms
   (`PaperLib.Derivation.evalDiffPoly_map`), specialization from univariate polynomials
   (`PaperLib.Derivation.evalDiffPoly_toUnivariate_zero`),
   and the chain-rule separant decomposition (`PaperLib.Derivation.apply_evalDiffPoly`,
   `PaperLib.Derivation.not_dvd_pderiv_last`).
2. **Blum's differential closure axioms** (`PaperLib.Derivation.IsDifferentiallyClosed`):
   equivalence with general non-divisibility
   (`PaperLib.Derivation.IsDifferentiallyClosed.exists_root_of_not_dvd`,
   `PaperLib.Derivation.IsDifferentiallyClosed.exists_root_of_not_dvd_factor`,
   `PaperLib.Derivation.isDifferentiallyClosed_iff_not_dvd_factor`), algebraic closedness of `K`
   and of its constant subfield (`PaperLib.Derivation.IsDifferentiallyClosed.isAlgClosed`,
   `PaperLib.Derivation.IsDifferentiallyClosed.isAlgClosed_constantSubfield`), solvability of
   additive (`D a = b`), logarithmic (`D a = f * a` with `a ≠ 0`), and higher-order homogeneous
   linear differential equations, invariance under differential algebra equivalences
   (`PaperLib.Derivation.IsDifferentiallyClosed.iff_of_algEquiv`), and concrete negative witnesses
   on `(ℚ, 0)` and `(AlgebraicClosure ℚ, 0)`.

## Main declarations

- `PaperLib.Derivation.evalDiffPoly`, `PaperLib.Derivation.evalDiffPoly_def`,
  `PaperLib.Derivation.evalDiffPoly_C`, `PaperLib.Derivation.evalDiffPoly_X`,
  `PaperLib.Derivation.evalDiffPoly_zero`, `PaperLib.Derivation.evalDiffPoly_one`,
  `PaperLib.Derivation.evalDiffPoly_add`, `PaperLib.Derivation.evalDiffPoly_sub`,
  `PaperLib.Derivation.evalDiffPoly_neg`, `PaperLib.Derivation.evalDiffPoly_mul`,
  `PaperLib.Derivation.evalDiffPoly_smul`, `PaperLib.Derivation.evalDiffPoly_pow`,
  `PaperLib.Derivation.evalDiffPoly_sum`, `PaperLib.Derivation.evalDiffPoly_prod`,
  `PaperLib.Derivation.evalDiffPoly_map`, `PaperLib.Derivation.evalDiffPoly_map_algebraMap`,
  `PaperLib.Derivation.evalDiffPoly_toUnivariate_zero`,
  `PaperLib.Derivation.evalDiffPoly_eq_eval_finSuccEquiv'`.
- `PaperLib.Derivation.apply_evalDiffPoly`, `PaperLib.Derivation.pderiv_last_ne_zero`,
  `PaperLib.Derivation.natDegree_pderiv_last`, `PaperLib.Derivation.not_dvd_pderiv_last`.
- `PaperLib.Derivation.IsDifferentiallyClosed`,
  `PaperLib.Derivation.IsDifferentiallyClosed.exists_root_of_not_dvd`,
  `PaperLib.Derivation.IsDifferentiallyClosed.exists_root_of_not_dvd_factor`,
  `PaperLib.Derivation.isDifferentiallyClosed_iff_not_dvd_factor`,
  `PaperLib.Derivation.IsDifferentiallyClosed.isAlgClosed`,
  `PaperLib.Derivation.IsDifferentiallyClosed.isAlgClosed_constantSubfield`,
  `PaperLib.Derivation.IsDifferentiallyClosed.exists_deriv_eq`,
  `PaperLib.Derivation.IsDifferentiallyClosed.exists_ne_zero_deriv_eq_mul`,
  `PaperLib.Derivation.IsDifferentiallyClosed.exists_ne_zero_of_linear`,
  `PaperLib.Derivation.IsDifferentiallyClosed.iff_of_algEquiv`.
- `PaperLib.Derivation.not_isDifferentiallyClosed_zero_rat`,
  `PaperLib.Derivation.not_isDifferentiallyClosed_zero_algClosure_rat`.
-/

public section

open scoped Polynomial

namespace PaperLib.Derivation

open _root_.Derivation

/-! ### Differential polynomial evaluation -/

section EvalDiffPoly

/-- Evaluation of a differential polynomial `P : MvPolynomial (Fin n) K` at `a : K` with
respect to an `R`-derivation `D : Derivation R K K`, substituting `D^[i.1] a` for `X i`. -/
@[expose] noncomputable def evalDiffPoly {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin n) K) (a : K) : K :=
  MvPolynomial.eval (fun i : Fin n ↦ D^[i.1] a) P

/-- Definitional unfolding of `PaperLib.Derivation.evalDiffPoly`. -/
theorem evalDiffPoly_def {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D P a = MvPolynomial.eval (fun i : Fin n ↦ D^[i.1] a) P := rfl

section EvalLemmas

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (D : Derivation R K K) {n : ℕ}

/-- `evalDiffPoly` sends constant polynomials `MvPolynomial.C c` to `c`. -/
@[simp, grind =]
theorem evalDiffPoly_C (c a : K) :
    evalDiffPoly D (MvPolynomial.C c : MvPolynomial (Fin n) K) a = c := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` evaluates the `i`-th jet indeterminate `MvPolynomial.X i` at `D^[i.1] a`. -/
@[simp, grind =]
theorem evalDiffPoly_X (i : Fin n) (a : K) :
    evalDiffPoly D (MvPolynomial.X i) a = D^[i.1] a := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` sends `0` to `0`. -/
@[simp, grind =]
theorem evalDiffPoly_zero (a : K) :
    evalDiffPoly D (0 : MvPolynomial (Fin n) K) a = 0 := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` sends `1` to `1`. -/
@[simp, grind =]
theorem evalDiffPoly_one (a : K) :
    evalDiffPoly D (1 : MvPolynomial (Fin n) K) a = 1 := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` distributes over addition. -/
@[simp, grind =]
theorem evalDiffPoly_add (P Q : MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D (P + Q) a = evalDiffPoly D P a + evalDiffPoly D Q a := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` distributes over subtraction. -/
@[simp, grind =]
theorem evalDiffPoly_sub (P Q : MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D (P - Q) a = evalDiffPoly D P a - evalDiffPoly D Q a := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` commutes with negation. -/
@[simp, grind =]
theorem evalDiffPoly_neg (P : MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D (-P) a = -evalDiffPoly D P a := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` distributes over multiplication. -/
@[simp, grind =]
theorem evalDiffPoly_mul (P Q : MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D (P * Q) a = evalDiffPoly D P a * evalDiffPoly D Q a := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` commutes with scalar multiplication by `c : K`. -/
@[simp, grind =]
theorem evalDiffPoly_smul (c : K) (P : MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D (c • P) a = c * evalDiffPoly D P a := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` commutes with natural powers. -/
@[simp, grind =]
theorem evalDiffPoly_pow (P : MvPolynomial (Fin n) K) (k : ℕ) (a : K) :
    evalDiffPoly D (P ^ k) a = evalDiffPoly D P a ^ k := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` commutes with finite sums. -/
@[simp]
theorem evalDiffPoly_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D (∑ i ∈ s, P i) a = ∑ i ∈ s, evalDiffPoly D (P i) a := by simp [evalDiffPoly_def]

/-- `evalDiffPoly` commutes with finite products. -/
@[simp]
theorem evalDiffPoly_prod {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D (∏ i ∈ s, P i) a = ∏ i ∈ s, evalDiffPoly D (P i) a := by simp [evalDiffPoly_def]

end EvalLemmas

private lemma iterate_map_of_comm {K L : Type*} (f : K → K) (g : L → L) (φ : K → L)
    (hφ : ∀ x : K, g (φ x) = φ (f x)) (k : ℕ) (a : K) :
    g^[k] (φ a) = φ (f^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hφ, Function.iterate_succ_apply']

/-- Differential polynomial evaluation commutes with differential ring homomorphisms. -/
theorem evalDiffPoly_map {R₁ R₂ K L : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing K] [CommRing L] [Algebra R₁ K] [Algebra R₂ L]
    (D_K : Derivation R₁ K K) (D_L : Derivation R₂ L L) (φ : K →+* L)
    (hφ : ∀ x : K, D_L (φ x) = φ (D_K x)) {n : ℕ} (P : MvPolynomial (Fin n) K) (a : K) :
    evalDiffPoly D_L (MvPolynomial.map φ P) (φ a) = φ (evalDiffPoly D_K P a) := by
  simp only [evalDiffPoly_def, iterate_map_of_comm D_K D_L φ hφ, MvPolynomial.eval_map]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

/-- Evaluating the image of `P : MvPolynomial (Fin n) F` in `MvPolynomial (Fin n) K` at `a : K`
coincides with `MvPolynomial.aeval (fun i : Fin n ↦ D^[i.1] a) P`. -/
theorem evalDiffPoly_map_algebraMap {R F K : Type*} [CommRing R] [CommRing F] [CommRing K]
    [Algebra R K] [Algebra F K] (D : Derivation R K K)
    {n : ℕ} (P : MvPolynomial (Fin n) F) (a : K) :
    evalDiffPoly D (MvPolynomial.map (algebraMap F K) P) a =
      MvPolynomial.aeval (fun i : Fin n ↦ D^[i.1] a) P := by
  simp [evalDiffPoly_def, MvPolynomial.eval_map, MvPolynomial.aeval_def]

/-- Evaluating the embedding `Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) p` of a
univariate polynomial `p : K[X]` into `MvPolynomial (Fin 1) K` recovers `p.eval a`. -/
@[simp]
theorem evalDiffPoly_toUnivariate_zero {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (p : Polynomial K) (a : K) :
    evalDiffPoly D (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) p) a =
      p.eval a := by
  rw [evalDiffPoly_def, Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval (fun i : Fin 1 ↦ D^[i.1] a)).comp MvPolynomial.C =
      RingHom.id K := by
    ext x; simp
  rw [hc, MvPolynomial.eval_X]
  rfl

/-- Evaluating `P : MvPolynomial (Fin (n + 1)) K` as a differential polynomial at `a` equals
evaluating the univariate polynomial `MvPolynomial.finSuccEquiv' K (Fin.last n) P` (with lower
variables specialized to `fun i : Fin n ↦ D^[i.1] a`) at `D^[n] a`. -/
theorem evalDiffPoly_eq_eval_finSuccEquiv' {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (a : K) :
    evalDiffPoly D P a =
      ((MvPolynomial.finSuccEquiv' K (Fin.last n) P).map
        (MvPolynomial.eval (fun i : Fin n ↦ D^[i.1] a))).eval (D^[n] a) := by
  have hvec : (Fin.last n).insertNth (D^[n] a) (fun i : Fin n ↦ D^[i.1] a) =
      fun i : Fin (n + 1) ↦ D^[i.1] a := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [evalDiffPoly_def, ← hvec]
  exact (MvPolynomial.polynomial_eval_map_finSuccEquiv' (RingHom.id K) (Fin.last n)
    (fun i : Fin n ↦ D^[i.1] a) (D^[n] a) P).symm

/-- Differential chain rule for `evalDiffPoly`: differentiating `evalDiffPoly D P a` expands via
the coefficientwise derivation `MvPolynomial.coeffDerivation` and formal partial derivatives. -/
theorem apply_evalDiffPoly {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) {n : ℕ} (P : MvPolynomial (Fin n) K) (a : K) :
    D (evalDiffPoly D P a) =
      evalDiffPoly D (MvPolynomial.coeffDerivation (Fin n) D P) a +
        ∑ i ∈ P.vars, evalDiffPoly D (MvPolynomial.pderiv i P) a * D^[i.1 + 1] a := by
  classical
  have hchain := apply_mvPolynomial_aeval (D_R := D) (D_S := D)
    (fun c : K ↦ rfl) (fun i : Fin n ↦ D^[i.1] a) P
  change D (MvPolynomial.eval₂ (RingHom.id K) (fun i : Fin n ↦ D^[i.1] a) P) =
    MvPolynomial.eval₂ (RingHom.id K) (fun i : Fin n ↦ D^[i.1] a)
      (MvPolynomial.coeffDerivation (Fin n) D P) +
      ∑ i ∈ P.vars, MvPolynomial.eval₂ (RingHom.id K) (fun i : Fin n ↦ D^[i.1] a)
        (MvPolynomial.pderiv i P) * D^[i.1 + 1] a
  simpa only [MvPolynomial.aeval_def, Algebra.algebraMap_self,
    RingHom.id_apply, Function.iterate_succ_apply'] using hchain

/-- In characteristic zero, the separant `MvPolynomial.pderiv (Fin.last n) P` of a differential
polynomial `P` of positive order-`n` degree is nonzero. -/
theorem pderiv_last_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) K}
    (hdeg : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    MvPolynomial.pderiv (Fin.last n) P ≠ 0 := by
  intro hS
  have hder : (MvPolynomial.finSuccEquiv' K (Fin.last n) P).derivative = 0 := by
    simpa [MvPolynomial.finSuccEquiv'_pderiv] using
      congrArg (MvPolynomial.finSuccEquiv' K (Fin.last n)) hS
  exact (Polynomial.derivative_ne_zero.mpr hdeg.ne') hder

/-- The separant `MvPolynomial.pderiv (Fin.last n) P` has strictly smaller order-`n` degree than
`P` whenever `P` has positive order-`n` degree. -/
theorem natDegree_pderiv_last {K : Type*} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) K}
    (hdeg : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    (MvPolynomial.finSuccEquiv' K (Fin.last n) (MvPolynomial.pderiv (Fin.last n) P)).natDegree <
      (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree := by
  rw [MvPolynomial.finSuccEquiv'_pderiv]
  exact Polynomial.natDegree_derivative_lt hdeg.ne'

/-- In characteristic zero, no differential polynomial `P` of positive order-`n` degree divides its
separant `MvPolynomial.pderiv (Fin.last n) P`. -/
theorem not_dvd_pderiv_last {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) K}
    (hdeg : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    ¬ (P ∣ MvPolynomial.pderiv (Fin.last n) P) := by
  rintro ⟨U, hU⟩
  have hS0 := pderiv_last_ne_zero hdeg
  have hU0 : U ≠ 0 := fun h ↦ hS0 (by rw [hU, h, mul_zero])
  let e := MvPolynomial.finSuccEquiv' K (Fin.last n)
  have heP0 : e P ≠ 0 := fun h ↦ hdeg.ne' (by simp [e, h])
  have heU0 : e U ≠ 0 := e.map_ne_zero_iff.mpr hU0
  have hdeg_eq : (e (MvPolynomial.pderiv (Fin.last n) P)).natDegree = (e P * e U).natDegree := by
    rw [← map_mul, ← hU]
  rw [Polynomial.natDegree_mul heP0 heU0] at hdeg_eq
  have _hdeg' : 0 < (e P).natDegree := hdeg
  have hlt : (e (MvPolynomial.pderiv (Fin.last n) P)).natDegree < (e P).natDegree :=
    natDegree_pderiv_last hdeg
  omega

end EvalDiffPoly

/-! ### Blum's differential closure class -/

section DifferentiallyClosed

/-- A differential field `(K, D)` is *differentially closed* (Blum's axioms) if every irreducible
differential polynomial `P : MvPolynomial (Fin (n + 1)) K` of positive order-`n` degree admits a
differential root `a : K` not annihilating any nonzero `Q` of strictly smaller order-`n` degree. -/
class IsDifferentiallyClosed {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (D : Derivation R K K) : Prop where
  exists_root_of_irreducible :
    ∀ (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) K),
      Irreducible P →
      0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree →
      Q ≠ 0 →
      (MvPolynomial.finSuccEquiv' K (Fin.last n) Q).natDegree <
        (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree →
      ∃ a : K, evalDiffPoly D P a = 0 ∧ evalDiffPoly D Q a ≠ 0

private lemma exists_pow_leadingCoeff_mul_eq_add {B : Type*} [CommRing B]
    (p q : Polynomial B) :
    ∃ (k : ℕ) (a r : Polynomial B),
      Polynomial.C (p.leadingCoeff ^ k) * q = a * p + r ∧
        (r = 0 ∨ r.natDegree < p.natDegree) := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind d ih =>
    by_cases hq0 : q = 0
    · exact ⟨0, 0, 0, by simp [hq0], Or.inl rfl⟩
    by_cases hlt : q.natDegree < p.natDegree
    · exact ⟨0, 0, q, by simp, Or.inr hlt⟩
    have hle : p.natDegree ≤ q.natDegree := not_lt.mp hlt
    let m := q.natDegree - p.natDegree
    let q₁ := Polynomial.C p.leadingCoeff * q - Polynomial.C q.leadingCoeff * Polynomial.X ^ m * p
    by_cases hq₁0 : q₁ = 0
    · refine ⟨1, Polynomial.C q.leadingCoeff * Polynomial.X ^ m, 0, ?_, Or.inl rfl⟩
      rw [pow_one, ← sub_eq_zero]
      simpa [q₁] using hq₁0
    have hdeg_le : q₁.natDegree ≤ q.natDegree := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_C_mul_le _ _) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.C q.leadingCoeff * Polynomial.X ^ m).natDegree ≤ m :=
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le m)
      omega
    have hcoeff_zero : q₁.coeff q.natDegree = 0 := by
      simp only [q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree]
      have hm_add : p.natDegree + m = q.natDegree := Nat.add_sub_cancel' hle
      have hcoeff_right :
          (Polynomial.C q.leadingCoeff * Polynomial.X ^ m * p).coeff q.natDegree =
            q.leadingCoeff * p.leadingCoeff := by
        rw [mul_assoc, Polynomial.coeff_C_mul, ← hm_add,
          Polynomial.coeff_X_pow_mul p m p.natDegree, Polynomial.coeff_natDegree]
      rw [hcoeff_right, mul_comm p.leadingCoeff q.leadingCoeff, sub_self]
    have hq₁_lt : q₁.natDegree < q.natDegree := by
      refine lt_of_le_of_ne hdeg_le fun heq ↦ ?_
      have hlc : q₁.coeff q₁.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₁0
      rw [heq] at hlc
      exact hlc hcoeff_zero
    obtain ⟨k₁, a₁, r₁, heq₁, hr₁⟩ := ih q₁.natDegree (hd ▸ hq₁_lt) q₁ rfl
    refine ⟨k₁ + 1, a₁ + Polynomial.C (p.leadingCoeff ^ k₁ * q.leadingCoeff) * Polynomial.X ^ m,
      r₁, ?_, hr₁⟩
    calc Polynomial.C (p.leadingCoeff ^ (k₁ + 1)) * q
        = Polynomial.C (p.leadingCoeff ^ k₁) * (Polynomial.C p.leadingCoeff * q) := by
            rw [pow_succ, map_mul, mul_assoc]
      _ = Polynomial.C (p.leadingCoeff ^ k₁) *
            (q₁ + Polynomial.C q.leadingCoeff * Polynomial.X ^ m * p) := by
            simp only [q₁, sub_add_cancel]
      _ = (a₁ + Polynomial.C (p.leadingCoeff ^ k₁ * q.leadingCoeff) * Polynomial.X ^ m) * p +
            r₁ := by
            rw [mul_add, ← mul_assoc, heq₁]; simp only [map_mul]; ring

/-- In a differentially closed field, any irreducible differential polynomial `P` of positive
order-`n` degree admits a differential root not annihilating any polynomial `Q` not divisible by
`P`. -/
theorem IsDifferentiallyClosed.exists_root_of_not_dvd {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) [IsDifferentiallyClosed D] (n : ℕ)
    (P Q : MvPolynomial (Fin (n + 1)) K) (hP : Irreducible P)
    (hdegP : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree)
    (hdvd : ¬ (P ∣ Q)) :
    ∃ a : K, evalDiffPoly D P a = 0 ∧ evalDiffPoly D Q a ≠ 0 := by
  let e := MvPolynomial.finSuccEquiv' K (Fin.last n)
  let p := e P
  let q := e Q
  have hp0 : p ≠ 0 := fun hp ↦ by
    dsimp [p] at hp
    rw [hp, Polynomial.natDegree_zero] at hdegP
    exact lt_irrefl 0 hdegP
  obtain ⟨k, a, r, heq, hr⟩ := exists_pow_leadingCoeff_mul_eq_add p q
  let L := e.symm (Polynomial.C p.leadingCoeff)
  let A := e.symm a
  let Rem := e.symm r
  have hidentity : L ^ k * Q = A * P + Rem := by
    apply e.injective
    simp only [map_mul, map_pow, map_add, L, A, Rem, e.apply_symm_apply]
    change Polynomial.C p.leadingCoeff ^ k * q = a * p + r
    rw [← map_pow, ← heq]
  have hR0 : Rem ≠ 0 := by
    intro hR
    have hdvd_prod : P ∣ L ^ k * Q := ⟨A, by rw [hidentity, hR, add_zero, mul_comm]⟩
    have hp_prime : Prime P := hP.prime
    rcases hp_prime.dvd_or_dvd hdvd_prod with hLk | hQ
    · obtain ⟨U, hU⟩ := hp_prime.dvd_of_dvd_pow hLk
      have heU : Polynomial.C p.leadingCoeff = p * e U := by
        simpa [L, p] using congrArg e hU
      have hlc0 : Polynomial.C p.leadingCoeff ≠ 0 :=
        Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      have heU0 : e U ≠ 0 := fun h ↦ hlc0 (by rw [heU, h, mul_zero])
      have hdeg_eq : (Polynomial.C p.leadingCoeff).natDegree = (p * e U).natDegree :=
        congrArg Polynomial.natDegree heU
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp0 heU0] at hdeg_eq
      have hdegP' : 0 < p.natDegree := hdegP
      omega
    · exact hdvd hQ
  have hr0 : r ≠ 0 := fun h ↦ hR0 (by dsimp [Rem]; rw [h, map_zero])
  have hdegR : (e Rem).natDegree < (e P).natDegree := by
    simpa [Rem, p] using hr.resolve_left hr0
  obtain ⟨x, hxP, hxR⟩ :=
    IsDifferentiallyClosed.exists_root_of_irreducible (D := D) n P Rem hP hdegP hR0 hdegR
  refine ⟨x, hxP, fun hxQ ↦ hxR ?_⟩
  have hev := congrArg (fun F ↦ evalDiffPoly D F x) hidentity
  simpa only [evalDiffPoly_mul, evalDiffPoly_pow, evalDiffPoly_add, hxQ, hxP, mul_zero,
    zero_add] using hev.symm

private lemma exists_irreducible_factor_pos_natDegree {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K)
    (hdegP : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree) :
    ∃ F : MvPolynomial (Fin (n + 1)) K,
      Irreducible F ∧ 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) F).natDegree ∧ F ∣ P := by
  classical
  let e := MvPolynomial.finSuccEquiv' K (Fin.last n)
  induction P using
      WellFounded.induction (wellFounded_dvdNotUnit (α := MvPolynomial (Fin (n + 1)) K)) with
  | h P ih =>
    by_cases hP_irr : Irreducible P
    · exact ⟨P, hP_irr, hdegP, dvd_refl P⟩
    have hP0 : P ≠ 0 := fun h ↦ hdegP.ne' (by simp [h])
    have hP_nu : ¬ IsUnit P := fun hU ↦
      hdegP.ne' (Polynomial.natDegree_eq_zero_of_isUnit (hU.map e.toRingHom))
    have hnot : ¬ (¬ IsUnit P ∧ ∀ A B, P = A * B → IsUnit A ∨ IsUnit B) :=
      fun h ↦ hP_irr (irreducible_iff.mpr h)
    rw [not_and_or, not_not] at hnot
    rcases hnot with hU | hAB
    · exact absurd hU hP_nu
    push Not at hAB
    obtain ⟨A, B, hP_eq, hA_nu, hB_nu⟩ := hAB
    have hA0 : A ≠ 0 := fun h ↦ hP0 (by rw [hP_eq, h, zero_mul])
    have hB0 : B ≠ 0 := fun h ↦ hP0 (by rw [hP_eq, h, mul_zero])
    have hmul_e : e P = e A * e B := by rw [hP_eq, map_mul]
    have hdeg_eq : (e P).natDegree = (e A).natDegree + (e B).natDegree :=
      (congrArg Polynomial.natDegree hmul_e).trans
        (Polynomial.natDegree_mul (e.map_ne_zero_iff.mpr hA0) (e.map_ne_zero_iff.mpr hB0))
    have hdegP' : 0 < (e P).natDegree := hdegP
    rcases Nat.lt_or_ge 0 (e A).natDegree with hA_pos | hA_zero
    · obtain ⟨F, hF_irr, hF_deg, hFA⟩ := ih A ⟨hA0, B, hB_nu, hP_eq⟩ hA_pos
      exact ⟨F, hF_irr, hF_deg, dvd_trans hFA ⟨B, hP_eq⟩⟩
    · have hB_pos : 0 < (e B).natDegree := by omega
      obtain ⟨F, hF_irr, hF_deg, hFB⟩ :=
        ih B ⟨hB0, A, hA_nu, hP_eq.trans (mul_comm A B)⟩ hB_pos
      exact ⟨F, hF_irr, hF_deg, dvd_trans hFB ⟨A, hP_eq.trans (mul_comm A B)⟩⟩

/-- In a differentially closed field, any differential polynomial `P` of positive order-`n` degree
admits a differential root not annihilating any polynomial `Q` divisible by no irreducible
factor `F` of `P` of positive order-`n` degree. -/
theorem IsDifferentiallyClosed.exists_root_of_not_dvd_factor {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) [IsDifferentiallyClosed D] (n : ℕ)
    (P Q : MvPolynomial (Fin (n + 1)) K)
    (hdegP : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree)
    (hdvd : ∀ F : MvPolynomial (Fin (n + 1)) K,
      Irreducible F → 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) F).natDegree →
      F ∣ P → ¬ (F ∣ Q)) :
    ∃ a : K, evalDiffPoly D P a = 0 ∧ evalDiffPoly D Q a ≠ 0 := by
  obtain ⟨F, hF_irr, hdegF, G, rfl⟩ := exists_irreducible_factor_pos_natDegree P hdegP
  obtain ⟨a, haF, haQ⟩ :=
    IsDifferentiallyClosed.exists_root_of_not_dvd D n F Q hF_irr hdegF
      (hdvd F hF_irr hdegF ⟨G, rfl⟩)
  exact ⟨a, by simp [haF], haQ⟩

/-- Characterization of `PaperLib.Derivation.IsDifferentiallyClosed` via general non-divisibility
by positive-degree irreducible factors. -/
theorem isDifferentiallyClosed_iff_not_dvd_factor {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) :
    IsDifferentiallyClosed D ↔
      ∀ (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) K),
        0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P).natDegree →
        (∀ F : MvPolynomial (Fin (n + 1)) K,
          Irreducible F → 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) F).natDegree →
          F ∣ P → ¬ (F ∣ Q)) →
        ∃ a : K, evalDiffPoly D P a = 0 ∧ evalDiffPoly D Q a ≠ 0 := by
  refine ⟨fun _ n P Q hdegP hdvd ↦
      IsDifferentiallyClosed.exists_root_of_not_dvd_factor D n P Q hdegP hdvd,
    fun h ↦ ⟨fun n P Q hP hdegP _ hdegQ ↦ h n P Q hdegP fun F hF _ hFP hFQ ↦ ?_⟩⟩
  obtain ⟨u, rfl⟩ := hF.associated_of_dvd hP hFP
  obtain ⟨G, rfl⟩ := hFQ
  let e := MvPolynomial.finSuccEquiv' K (Fin.last n)
  have heF0 : e F ≠ 0 := e.map_ne_zero_iff.mpr hF.ne_zero
  have heG0 : e G ≠ 0 := by
    intro h0
    have hG0 : G = 0 := e.injective (by simpa [e] using h0)
    subst hG0
    simp at *
  have hu0 : (e (u : MvPolynomial (Fin (n + 1)) K)).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (u.isUnit.map e.toRingHom)
  have hu_ne : e (u : MvPolynomial (Fin (n + 1)) K) ≠ 0 :=
    (u.isUnit.map e.toRingHom).ne_zero
  have hdegP' : (e (F * ↑u)).natDegree = (e F).natDegree := by
    rw [map_mul, Polynomial.natDegree_mul heF0 hu_ne, hu0, add_zero]
  have hdegQ' : (e (F * G)).natDegree = (e F).natDegree + (e G).natDegree := by
    rw [map_mul, Polynomial.natDegree_mul heF0 heG0]
  have _hdegP'' : 0 < (e (F * ↑u)).natDegree := hdegP
  have hdegQ'' : (e (F * G)).natDegree < (e (F * ↑u)).natDegree := hdegQ
  omega

/-- Every differentially closed field is algebraically closed. -/
theorem IsDifferentiallyClosed.isAlgClosed {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (D : Derivation R K K) [IsDifferentiallyClosed D] : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p _ hp ↦ ?_
  let e := MvPolynomial.finSuccEquiv' K (Fin.last 0)
  let P : MvPolynomial (Fin 1) K := Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) p
  have heP : e P = p.map MvPolynomial.C := by
    change e.toRingHom (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 1)) p) =
      p.map MvPolynomial.C
    rw [Polynomial.hom_eval₂]
    refine Polynomial.eval₂_congr (by ext c; simp [e]) ?_ rfl
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    change e (MvPolynomial.X 0) = Polynomial.X
    rw [h0]
    exact MvPolynomial.finSuccEquiv'_X_self (Fin.last 0)
  have hP_irr : Irreducible P := by
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    change Irreducible (e P)
    rw [heP]
    have hmap : p.map MvPolynomial.C =
        (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial (Fin 0) K)) p := rfl
    let e₀ := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm
    have hcomp : Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial (Fin 0) K) =
        (Polynomial.mapAlgEquiv e₀).toRingHom := by
      ext x <;> simp [e₀]
    rw [hmap, hcomp]
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv e₀).toMulEquiv).mpr hp
  have hdegP : 0 < (e P).natDegree := by
    rw [heP, Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 0) K)]
    exact hp.natDegree_pos
  have hdeg1 : (e (1 : MvPolynomial (Fin 1) K)).natDegree < (e P).natDegree := by
    simpa only [map_one, Polynomial.natDegree_one] using hdegP
  obtain ⟨a, ha, _⟩ :=
    IsDifferentiallyClosed.exists_root_of_irreducible (D := D) 0 P 1 hP_irr hdegP one_ne_zero hdeg1
  exact ⟨a, by simpa only [P, evalDiffPoly_toUnivariate_zero] using ha⟩

private noncomputable def mapDerivRange {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (q : Polynomial K) (N : ℕ) : Polynomial K :=
  ∑ i ∈ Finset.range N, Polynomial.monomial i (D (q.coeff i))

private lemma mapDerivRange_eq {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (q : Polynomial K) {N : ℕ} (hN : q.natDegree < N) :
    mapDerivRange D q N = mapDerivRange D q (q.natDegree + 1) := by
  have hsub : Finset.range (q.natDegree + 1) ⊆ Finset.range N := Finset.range_mono hN
  refine (Finset.sum_subset hsub fun i _ hi ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, Polynomial.monomial_zero_right]

private lemma apply_polynomial_eval {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (q : Polynomial K) (c : K) :
    D (q.eval c) = (mapDerivRange D q (q.natDegree + 1)).eval c + q.derivative.eval c * D c := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    let N := max p.natDegree q.natDegree + 1
    have hNpq : (p + q).natDegree < N :=
      Nat.lt_succ_of_le ((Polynomial.natDegree_add_le p q).trans (le_refl _))
    have hadd : mapDerivRange D (p + q) ((p + q).natDegree + 1) =
        mapDerivRange D p (p.natDegree + 1) + mapDerivRange D q (q.natDegree + 1) := by
      rw [← mapDerivRange_eq D (p + q) (N := N) hNpq,
        ← mapDerivRange_eq D p (N := N) (Nat.lt_succ_of_le (le_max_left _ _)),
        ← mapDerivRange_eq D q (N := N) (Nat.lt_succ_of_le (le_max_right _ _))]
      simp only [mapDerivRange, Polynomial.coeff_add, map_add, Finset.sum_add_distrib]
    rw [Polynomial.eval_add, map_add, hadd, Polynomial.eval_add, Polynomial.derivative_add,
      Polynomial.eval_add, hp, hq]
    ring
  | monomial n a =>
    have hmon : mapDerivRange D (Polynomial.monomial n a)
        ((Polynomial.monomial n a).natDegree + 1) = Polynomial.monomial n (D a) := by
      rw [← mapDerivRange_eq D _ (Nat.lt_succ_of_le (Polynomial.natDegree_monomial_le a))]
      simp only [mapDerivRange, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single n (fun b _ hbn ↦ by simp [hbn.symm])
        (fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim)]
      simp
    rw [hmon, Polynomial.eval_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    ring

/-- In characteristic zero, the constant subfield `D.constantSubfield` of a differentially closed
field `(K, D)` is algebraically closed. -/
theorem IsDifferentiallyClosed.isAlgClosed_constantSubfield {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [CharZero K] (D : Derivation R K K) [IsDifferentiallyClosed D] :
    IsAlgClosed D.constantSubfield := by
  have : IsAlgClosed K := IsDifferentiallyClosed.isAlgClosed D
  refine IsAlgClosed.of_exists_root D.constantSubfield fun p _ hp ↦ ?_
  let ι := D.constantSubfield.subtype
  let p_K := p.map ι
  have hpK_deg : p_K.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact (Polynomial.degree_pos_of_irreducible hp).ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p_K hpK_deg
  have hmap_zero : mapDerivRange D p_K (p_K.natDegree + 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [p_K, Polynomial.coeff_map, ι, Subfield.coe_subtype,
      mem_constantSubfield_iff.mp (p.coeff i).2, Polynomial.monomial_zero_right]
  have hderiv_ne : p_K.derivative.eval c ≠ 0 := by
    intro hder0
    obtain ⟨u, v, huv⟩ := hp.separable
    have hev := congrArg (fun f : Polynomial D.constantSubfield ↦ (f.map ι).eval c) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, ← Polynomial.derivative_map] at hev
    change (u.map ι).eval c * p_K.eval c + (v.map ι).eval c * p_K.derivative.eval c = 1 at hev
    rw [hc, hder0, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hDc : D c = 0 := by
    have hd : D (p_K.eval c) = 0 := by rw [hc, map_zero]
    rw [apply_polynomial_eval D p_K c, hmap_zero, Polynomial.eval_zero, zero_add] at hd
    exact (mul_eq_zero.mp hd).resolve_left hderiv_ne
  refine ⟨⟨c, mem_constantSubfield_iff.mpr hDc⟩, Subtype.val_injective ?_⟩
  have hev : ι (p.eval ⟨c, mem_constantSubfield_iff.mpr hDc⟩) = (p.map ι).eval c := by
    change ι (p.eval₂ (RingHom.id D.constantSubfield) ⟨c, mem_constantSubfield_iff.mpr hDc⟩) =
      (p.map ι).eval c
    rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]; rfl
  exact hev.trans hc

/-- In a differentially closed field, every element has an antiderivative `D a = b`. -/
theorem IsDifferentiallyClosed.exists_deriv_eq {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) [IsDifferentiallyClosed D] (b : K) :
    ∃ a : K, D a = b := by
  let e := MvPolynomial.finSuccEquiv' K (Fin.last 1)
  let P : MvPolynomial (Fin 2) K := MvPolynomial.X 1 - MvPolynomial.C b
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  have heP : e P = Polynomial.X - Polynomial.C (MvPolynomial.C b) := by
    simp only [e, P, map_sub, h1, MvPolynomial.finSuccEquiv'_X_self, MvPolynomial.finSuccEquiv'_C]
  have hP_irr : Irreducible P := by
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    change Irreducible (e P)
    rw [heP]
    exact Polynomial.irreducible_X_sub_C _
  have hdegP : 0 < (e P).natDegree := by rw [heP, Polynomial.natDegree_X_sub_C]; exact zero_lt_one
  have hdeg1 : (e (1 : MvPolynomial (Fin 2) K)).natDegree < (e P).natDegree := by
    simpa only [map_one, Polynomial.natDegree_one] using hdegP
  obtain ⟨a, ha, _⟩ :=
    IsDifferentiallyClosed.exists_root_of_irreducible (D := D) 1 P 1 hP_irr hdegP one_ne_zero hdeg1
  refine ⟨a, sub_eq_zero.mp ?_⟩
  simpa [P] using ha

/-- In a differentially closed field, every first-order homogeneous linear differential equation
`D a = f * a` admits a nonzero solution `a ≠ 0`. -/
theorem IsDifferentiallyClosed.exists_ne_zero_deriv_eq_mul {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) [IsDifferentiallyClosed D] (f : K) :
    ∃ a : K, a ≠ 0 ∧ D a = f * a := by
  let e := MvPolynomial.finSuccEquiv' K (Fin.last 1)
  let P : MvPolynomial (Fin 2) K := MvPolynomial.X 1 - MvPolynomial.C f * MvPolynomial.X 0
  let Q : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  have h0 : (0 : Fin 2) = (Fin.last 1).succAbove 0 := rfl
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  have heQ : e Q = Polynomial.C (MvPolynomial.X 0) := by
    simp only [e, Q, h0, MvPolynomial.finSuccEquiv'_X_succAbove]
  have heP : e P = Polynomial.X - Polynomial.C (MvPolynomial.C f * MvPolynomial.X 0) := by
    simp only [e, P, map_sub, map_mul, h1, h0, MvPolynomial.finSuccEquiv'_X_self,
      MvPolynomial.finSuccEquiv'_C, MvPolynomial.finSuccEquiv'_X_succAbove]
  have hP_irr : Irreducible P := by
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    change Irreducible (e P)
    rw [heP]
    exact Polynomial.irreducible_X_sub_C _
  have hdegP : 0 < (e P).natDegree := by rw [heP, Polynomial.natDegree_X_sub_C]; exact zero_lt_one
  have hdegQ : (e Q).natDegree < (e P).natDegree := by
    rw [heQ, Polynomial.natDegree_C]; exact hdegP
  obtain ⟨a, haP, haQ⟩ :=
    IsDifferentiallyClosed.exists_root_of_irreducible (D := D) 1 P Q hP_irr hdegP
      (MvPolynomial.X_ne_zero 0) hdegQ
  refine ⟨a, by simpa [Q] using haQ, sub_eq_zero.mp ?_⟩
  simpa [P] using haP

/-- In a differentially closed field, every homogeneous linear differential equation of positive
order `m > 0` with nonzero leading coefficient `c (Fin.last m) ≠ 0` admits a nonzero solution. -/
theorem IsDifferentiallyClosed.exists_ne_zero_of_linear {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (D : Derivation R K K) [IsDifferentiallyClosed D] {m : ℕ}
    (c : Fin (m + 1) → K) (hm : 0 < m) (hc : c (Fin.last m) ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∑ i : Fin (m + 1), c i * D^[i.1] a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let e := MvPolynomial.finSuccEquiv' K (Fin.last (n + 1))
  let P : MvPolynomial (Fin (n + 2)) K :=
    ∑ i : Fin (n + 2), MvPolynomial.C (c i) * MvPolynomial.X i
  let Q : MvPolynomial (Fin (n + 2)) K := MvPolynomial.X 0
  let p₀ : MvPolynomial (Fin (n + 1)) K :=
    ∑ j : Fin (n + 1), MvPolynomial.C (c j.castSucc) * MvPolynomial.X j
  let cₙ := c (Fin.last (n + 1))
  have hcn : cₙ ≠ 0 := hc
  have heP : e P = Polynomial.C (MvPolynomial.C cₙ) *
      (Polynomial.X - Polynomial.C (-(MvPolynomial.C cₙ⁻¹ * p₀))) := by
    have hsplit : P = (∑ j : Fin (n + 1), MvPolynomial.C (c j.castSucc) *
        MvPolynomial.X j.castSucc) + MvPolynomial.C cₙ * MvPolynomial.X (Fin.last (n + 1)) :=
      Fin.sum_univ_castSucc fun i : Fin (n + 2) ↦ MvPolynomial.C (c i) * MvPolynomial.X i
    have hsucc : ∀ j : Fin (n + 1), j.castSucc = (Fin.last (n + 1)).succAbove j :=
      fun j ↦ (congrFun Fin.succAbove_last j).symm
    rw [hsplit, map_add, map_sum, map_mul, MvPolynomial.finSuccEquiv'_C,
      MvPolynomial.finSuccEquiv'_X_self]
    have hsum_eq :
        ∑ j : Fin (n + 1), e (MvPolynomial.C (c j.castSucc) * MvPolynomial.X j.castSucc) =
          Polynomial.C p₀ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.finSuccEquiv'_C, hsucc j, MvPolynomial.finSuccEquiv'_X_succAbove,
        ← map_mul]
    have hcancel : MvPolynomial.C cₙ * -(MvPolynomial.C cₙ⁻¹ * p₀) = -p₀ := by
      rw [mul_neg, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hcn, MvPolynomial.C_1,
        one_mul]
    rw [hsum_eq, mul_sub, ← map_mul, hcancel, map_neg, sub_neg_eq_add]
    exact add_comm _ _
  obtain ⟨u, hu⟩ := (hcn.isUnit.map MvPolynomial.C).map Polynomial.C
  have hP_irr : Irreducible P := by
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    change Irreducible (e P)
    rw [heP, ← hu, irreducible_units_mul]
    exact Polynomial.irreducible_X_sub_C _
  have hinv : (MvPolynomial.C cₙ⁻¹ : MvPolynomial (Fin (n + 1)) K) * MvPolynomial.C cₙ = 1 := by
    rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hcn, MvPolynomial.C_1]
  have hdegP : 0 < (e P).natDegree := by
    rw [heP, Polynomial.natDegree_C_mul_eq_of_mul_eq_one hinv, Polynomial.natDegree_X_sub_C]
    exact zero_lt_one
  have h0 : (0 : Fin (n + 2)) = (Fin.last (n + 1)).succAbove 0 := rfl
  have heQ : e Q = Polynomial.C (MvPolynomial.X 0) := by
    simp only [e, Q, h0, MvPolynomial.finSuccEquiv'_X_succAbove]
  have hdegQ : (e Q).natDegree < (e P).natDegree := by
    rw [heQ, Polynomial.natDegree_C]
    exact hdegP
  obtain ⟨a, haP, haQ⟩ :=
    IsDifferentiallyClosed.exists_root_of_irreducible (D := D) (n + 1) P Q hP_irr hdegP
      (MvPolynomial.X_ne_zero 0) hdegQ
  refine ⟨a, by simpa [Q] using haQ, ?_⟩
  simpa [P] using haP

private lemma isDifferentiallyClosed_of_ringEquiv {R₁ R₂ K L : Type*} [CommRing R₁] [CommRing R₂]
    [Field K] [Field L] [Algebra R₁ K] [Algebra R₂ L]
    {D_K : Derivation R₁ K K} {D_L : Derivation R₂ L L}
    (e : K ≃+* L) (he : ∀ x : K, e (D_K x) = D_L (e x)) [IsDifferentiallyClosed D_K] :
    IsDifferentiallyClosed D_L where
  exists_root_of_irreducible n P Q hP hdegP hQ hdegQ := by
    let Φ := MvPolynomial.mapEquiv (Fin (n + 1)) e
    let P₀ := Φ.symm P
    let Q₀ := Φ.symm Q
    have hP₀ : Irreducible P₀ := (MulEquiv.irreducible_iff Φ.symm.toMulEquiv).mpr hP
    have hQ₀ : Q₀ ≠ 0 := Φ.symm.map_ne_zero_iff.mpr hQ
    have hinj : Function.Injective (MvPolynomial.map (e.symm : L →+* K) :
        MvPolynomial (Fin n) L →+* MvPolynomial (Fin n) K) :=
      MvPolynomial.map_injective (e.symm : L →+* K) e.symm.injective
    have hdeg_eq : ∀ F : MvPolynomial (Fin (n + 1)) L,
        (MvPolynomial.finSuccEquiv' K (Fin.last n) (Φ.symm F)).natDegree =
          (MvPolynomial.finSuccEquiv' L (Fin.last n) F).natDegree := fun F ↦ by
      have hmap : Φ.symm F = MvPolynomial.map (e.symm : L →+* K) F := rfl
      rw [hmap, MvPolynomial.finSuccEquiv'_map, Polynomial.natDegree_map_eq_of_injective hinj]
    have hdegP₀ : 0 < (MvPolynomial.finSuccEquiv' K (Fin.last n) P₀).natDegree := by
      rw [hdeg_eq P]; exact hdegP
    have hdegQ₀ : (MvPolynomial.finSuccEquiv' K (Fin.last n) Q₀).natDegree <
        (MvPolynomial.finSuccEquiv' K (Fin.last n) P₀).natDegree := by
      rw [hdeg_eq Q, hdeg_eq P]; exact hdegQ
    obtain ⟨a₀, haP₀, haQ₀⟩ :=
      IsDifferentiallyClosed.exists_root_of_irreducible (D := D_K) n P₀ Q₀ hP₀ hdegP₀ hQ₀ hdegQ₀
    have he' : ∀ x : K, D_L (e x) = e (D_K x) := fun x ↦ (he x).symm
    refine ⟨e a₀, ?_, ?_⟩
    · have hPeq : P = MvPolynomial.map (e : K →+* L) P₀ := (Φ.apply_symm_apply P).symm
      rw [hPeq]
      change evalDiffPoly D_L (MvPolynomial.map (e : K →+* L) P₀) ((e : K →+* L) a₀) = 0
      rw [evalDiffPoly_map D_K D_L (e : K →+* L) he' P₀ a₀, haP₀, map_zero]
    · have hQeq : Q = MvPolynomial.map (e : K →+* L) Q₀ := (Φ.apply_symm_apply Q).symm
      rw [hQeq]
      change evalDiffPoly D_L (MvPolynomial.map (e : K →+* L) Q₀) ((e : K →+* L) a₀) ≠ 0
      rw [evalDiffPoly_map D_K D_L (e : K →+* L) he' Q₀ a₀]
      exact e.map_ne_zero_iff.mpr haQ₀

/-- Differential closedness is invariant under differential `R`-algebra equivalences. -/
theorem IsDifferentiallyClosed.iff_of_algEquiv {R K L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] {D_K : Derivation R K K} {D_L : Derivation R L L}
    (e : K ≃ₐ[R] L) (he : ∀ x : K, e (D_K x) = D_L (e x)) :
    IsDifferentiallyClosed D_K ↔ IsDifferentiallyClosed D_L := by
  have he_symm : ∀ y : L, e.symm (D_L y) = D_K (e.symm y) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  exact ⟨fun _ ↦ isDifferentiallyClosed_of_ringEquiv e.toRingEquiv he,
    fun _ ↦ isDifferentiallyClosed_of_ringEquiv e.symm.toRingEquiv he_symm⟩

/-- Concrete negative witness: `(ℚ, 0)` is not differentially closed because `D a = 1` has no
solution under the zero derivation. -/
theorem not_isDifferentiallyClosed_zero_rat : ¬ IsDifferentiallyClosed (0 : Derivation ℚ ℚ ℚ) := by
  intro h
  obtain ⟨a, ha⟩ := IsDifferentiallyClosed.exists_deriv_eq (0 : Derivation ℚ ℚ ℚ) (1 : ℚ)
  simp at ha

/-- Concrete negative witness: even an algebraically closed field equipped with the zero derivation
is not differentially closed, as `(AlgebraicClosure ℚ, 0)` lacks a primitive of `1`. -/
theorem not_isDifferentiallyClosed_zero_algClosure_rat :
    ¬ IsDifferentiallyClosed (0 : Derivation ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)) := by
  intro h
  obtain ⟨a, ha⟩ := IsDifferentiallyClosed.exists_deriv_eq
    (0 : Derivation ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)) 1
  simp at ha

end DifferentiallyClosed

end PaperLib.Derivation
