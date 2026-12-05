module

public import PaperLib.Combinatorics.AssociationScheme.Terwilliger
public import PaperLib.LinearAlgebra.LeonardPair.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# P- and Q-Polynomial Association Schemes

Develops $P$- and $Q$-polynomial association schemes on top of
`PaperLib.Combinatorics.AssociationScheme.Terwilliger` and
`PaperLib.LinearAlgebra.LeonardPair.Defs`:
1. Hadamard powers/polynomials, `IsSymmAssociationScheme.IsPPolynomial`,
   `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomialOrder`, and dual-adjacency /
   Hadamard equivalences.
2. `AssociationScheme.kreinMatrix`, Krein algebra identities, irreducible-tridiagonal
   characterizations, and distinctness of eigenvalues and dual eigenvalues.
3. Positive and swapped-order negative witnesses on `completeSchemeAdj` and `cycleFourSchemeAdj`.
-/

public section

open scoped Matrix Polynomial
open AssociationScheme

private lemma eq_of_sum_smul_eq {V ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {b : ι → V} (hb : LinearIndependent ℂ b) {c d : ι → ℂ}
    (h : ∑ i, c i • b i = ∑ i, d i • b i) (i : ι) : c i = d i :=
  sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb (c - d)
    (by simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact h) i)

private lemma aeval_eq_sum_range {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] (a : A)
    {p : Polynomial R} {n : ℕ} (hn : p.natDegree < n) :
    Polynomial.aeval a p = ∑ m ∈ Finset.range n, p.coeff m • a ^ m := by
  conv_lhs => rw [Polynomial.as_sum_range' p n hn, map_sum]
  simp [Polynomial.aeval_monomial, Algebra.smul_def]

private lemma exists_poly_of_three_term_rec {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {d : ℕ} (B : ℕ → A) (hB0 : B 0 = 1) (a b c : ℕ → K)
    (hrec : ∀ m, m + 2 ≤ d →
      B 1 * B (m + 1) = a m • B m + b m • B (m + 1) + c m • B (m + 2))
    (hc : ∀ m, m + 2 ≤ d → c m ≠ 0) :
    ∀ n ≤ d, ∃ p : Polynomial K, p.natDegree = n ∧ B n = Polynomial.aeval (B 1) p := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rcases Nat.lt_trichotomy n 1 with h0 | rfl | _
    · obtain rfl : n = 0 := by omega
      exact ⟨1, Polynomial.natDegree_one, by simpa using hB0⟩
    · exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨p₀, hp₀_d, hp₀_e⟩ := ih m (by omega) (by omega)
      obtain ⟨p₁, hp₁_d, hp₁_e⟩ := ih (m + 1) (by omega) (by omega)
      have hp₁0 : p₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp₁_d; omega
      have hx : (Polynomial.X * p₁).natDegree = m + 2 := by
        rw [Polynomial.natDegree_X_mul hp₁0, hp₁_d]
      let q := Polynomial.X * p₁ - (Polynomial.C (a m) * p₀ + Polynomial.C (b m) * p₁)
      have hdeg : q.natDegree = m + 2 := (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [hp₀_d, hx]; omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [hp₁_d, hx]; omega))))).trans hx
      have hqa : Polynomial.aeval (B 1) q = c m • B (m + 2) := by
        simp only [q, map_sub, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          ← Algebra.smul_def, ← hp₀_e, ← hp₁_e, hrec m hn]; abel
      refine ⟨Polynomial.C (c m)⁻¹ * q,
        (Polynomial.natDegree_C_mul (inv_ne_zero (hc m hn))).trans hdeg, ?_⟩
      rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, hqa, smul_smul,
        inv_mul_cancel₀ (hc m hn), one_smul]

section DefinitionsAndHadamard
namespace AssociationScheme
variable {X : Type*}

/-- The $n$-th Hadamard power $M^{\odot n}$ of $M$, with $M^{\odot 0} = J_X$. -/
def hadamardPow (M : Matrix X X ℂ) : ℕ → Matrix X X ℂ
  | 0 => allOnes X ℂ | n + 1 => hadamardPow M n ⊙ M

/-- Definitional equation for `AssociationScheme.hadamardPow`. -/
lemma hadamardPow_def (M : Matrix X X ℂ) (n : ℕ) :
    hadamardPow M n = Nat.rec (allOnes X ℂ) (fun _ acc ↦ acc ⊙ M) n := by
  induction n with | zero => rfl | succ _ ih => simp [hadamardPow, ih]

/-- Base case `hadamardPow M 0 = allOnes X ℂ`. -/
@[simp] lemma hadamardPow_zero (M : Matrix X X ℂ) : hadamardPow M 0 = allOnes X ℂ := by rfl

/-- Inductive step `hadamardPow M (n + 1) = hadamardPow M n ⊙ M`. -/
@[simp] lemma hadamardPow_succ (M : Matrix X X ℂ) (n : ℕ) :
    hadamardPow M (n + 1) = hadamardPow M n ⊙ M := by rfl

/-- Entrywise evaluation of `AssociationScheme.hadamardPow`. -/
@[simp, grind =] lemma hadamardPow_apply (M : Matrix X X ℂ) (n : ℕ) (x y : X) :
    hadamardPow M n x y = (M x y) ^ n := by
  induction n with | zero => simp | succ _ ih => simp [hadamardPow_succ, ih, pow_succ]

/-- Evaluation of `q : Polynomial ℂ` at `M` with respect to the Hadamard product. -/
noncomputable def hadamardAeval (M : Matrix X X ℂ) (q : Polynomial ℂ) : Matrix X X ℂ :=
  q.sum fun n c ↦ c • hadamardPow M n

/-- Definitional unfolding of `AssociationScheme.hadamardAeval`. -/
lemma hadamardAeval_def (M : Matrix X X ℂ) (q : Polynomial ℂ) :
    hadamardAeval M q = q.sum fun n c ↦ c • hadamardPow M n := by rfl

/-- Entrywise evaluation of `AssociationScheme.hadamardAeval` equals polynomial evaluation. -/
@[simp, grind =] lemma hadamardAeval_apply (M : Matrix X X ℂ) (q : Polynomial ℂ) (x y : X) :
    hadamardAeval M q x y = q.eval (M x y) := by
  rw [hadamardAeval_def, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  simp [Matrix.sum_apply, hadamardPow_apply, mul_comm]

/-- Hadamard evaluation of a constant polynomial scales `allOnes X ℂ`. -/
@[simp] lemma hadamardAeval_C (M : Matrix X X ℂ) (c : ℂ) :
    hadamardAeval M (Polynomial.C c) = c • allOnes X ℂ := by ext; simp

/-- Hadamard evaluation of `Polynomial.X` returns `M`. -/
@[simp] lemma hadamardAeval_X (M : Matrix X X ℂ) : hadamardAeval M Polynomial.X = M := by ext; simp

/-- Hadamard evaluation preserves addition. -/
@[simp] lemma hadamardAeval_add (M : Matrix X X ℂ) (p q : Polynomial ℂ) :
    hadamardAeval M (p + q) = hadamardAeval M p + hadamardAeval M q := by ext; simp

/-- Hadamard evaluation commutes with scalar multiplication. -/
@[simp] lemma hadamardAeval_smul (M : Matrix X X ℂ) (c : ℂ) (q : Polynomial ℂ) :
    hadamardAeval M (c • q) = c • hadamardAeval M q := by ext; simp

/-- Hadamard evaluation maps polynomial products to Hadamard products. -/
@[simp] lemma hadamardAeval_mul (M : Matrix X X ℂ) (p q : Polynomial ℂ) :
    hadamardAeval M (p * q) = hadamardAeval M p ⊙ hadamardAeval M q := by ext; simp
end AssociationScheme

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {i₀ : I} {A : I → Matrix X X ℂ}

namespace IsSymmAssociationScheme
/-- Symmetric scheme `(A i)` is $P$-polynomial for `ord` when `ord 0 = i₀` and each `A (ord r)`
is an exact degree-`r` polynomial in `A (ord 1)` for `0 < d`. -/
def IsPPolynomial {d : ℕ} (_hsym : IsSymmAssociationScheme i₀ A) (ord : Fin (d + 1) ≃ I) : Prop :=
  ord 0 = i₀ ∧ ∀ hd : 0 < d, ∀ r : Fin (d + 1), ∃ p : Polynomial ℂ, p.natDegree = r.val ∧
    A (ord r) = Polynomial.aeval (A (ord ⟨1, Nat.succ_lt_succ hd⟩)) p

/-- Definitional unfolding of `IsSymmAssociationScheme.IsPPolynomial`. -/
lemma isPPolynomial_def {d : ℕ} (hsym : IsSymmAssociationScheme i₀ A) (ord : Fin (d + 1) ≃ I) :
    hsym.IsPPolynomial ord ↔ ord 0 = i₀ ∧ ∀ hd : 0 < d, ∀ r : Fin (d + 1), ∃ p : Polynomial ℂ,
      p.natDegree = r.val ∧
      A (ord r) = Polynomial.aeval (A (ord ⟨1, Nat.succ_lt_succ hd⟩)) p := Iff.rfl

/-- Unfolding characterization of `IsSymmAssociationScheme.IsPPolynomial`. -/
@[simp, grind =] lemma isPPolynomial_iff {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} : hsym.IsPPolynomial ord ↔ ord 0 = i₀ ∧ ∀ hd : 0 < d,
      ∀ r : Fin (d + 1), ∃ p : Polynomial ℂ, p.natDegree = r.val ∧
        A (ord r) = Polynomial.aeval (A (ord ⟨1, Nat.succ_lt_succ hd⟩)) p := Iff.rfl

/-- Initial index under a $P$-polynomial ordering equals `i₀`. -/
lemma isPPolynomial_i₀ {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A} {ord : Fin (d + 1) ≃ I}
    (hp : hsym.IsPPolynomial ord) : ord 0 = i₀ := hp.1

/-- For `d = 0`, any ordering sending `0 ↦ i₀` yields a $P$-polynomial structure. -/
lemma isPPolynomial_zero (hsym : IsSymmAssociationScheme i₀ A) (ord : Fin 1 ≃ I)
    (h0 : ord 0 = i₀) : hsym.IsPPolynomial ord := ⟨h0, fun hd ↦ absurd hd (Nat.lt_irrefl 0)⟩

/-- Every relation in a $P$-polynomial ordering has positive valency. -/
lemma IsPPolynomial.valency_pos {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (_hp : hsym.IsPPolynomial ord) (r : Fin (d + 1)) :
    0 < valency A (ord r) := hsym.1.valency_pos (ord r)

/-- Exact-degree polynomial witness for `A (ord r)` when `0 < d`. -/
lemma IsPPolynomial.exists_poly {d : ℕ} {hsym : IsSymmAssociationScheme i₀ A}
    {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord) (hd : 0 < d) (r : Fin (d + 1)) :
    ∃ p : Polynomial ℂ, p.natDegree = r.val ∧
      A (ord r) = Polynomial.aeval (A (ord ⟨1, Nat.succ_lt_succ hd⟩)) p := hp.2 hd r
end IsSymmAssociationScheme

/-- Hadamard multiplication on the Bose–Mesner algebra multiplies `(A i)`-coefficients. -/
theorem IsAssociationScheme.hadamard_sum_adj (hA : IsAssociationScheme i₀ A) (c d : I → ℂ) :
    (∑ i : I, c i • A i) ⊙ (∑ i : I, d i • A i) = ∑ i : I, (c i * d i) • A i := by
  classical
  ext x y; obtain ⟨k, hk, _⟩ := hA.existsUnique_apply_eq_one x y
  have hs : ∀ f : I → ℂ, (∑ i : I, f i • A i) x y = f k := fun f ↦ by
    rw [Matrix.sum_apply, Finset.sum_eq_single k (fun _ _ hi ↦ by
      simp [apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix hA.sum_eq_allOnes hk hi])
      (by simp)]
    simp [hk]
  simp [hs]

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis
variable {hA : IsAssociationScheme i₀ A} [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}

private lemma card_ne_zero (hA : IsAssociationScheme i₀ A) : (Fintype.card X : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'

/-- Basis `(E j)` is $Q$-polynomial for `ordJ` when `ordJ 0 = j₀` and each column `Q · (ordJ j)`
is an exact degree-`j` polynomial in `Q · (ordJ 1)` for `0 < d`. -/
def IsQPolynomialOrder {d : ℕ} (_hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (ordJ : Fin (d + 1) ≃ J) : Prop :=
  ordJ 0 = j₀ ∧ ∀ hd : 0 < d, ∀ j : Fin (d + 1), ∃ q : Polynomial ℂ, q.natDegree = j.val ∧
    ∀ i : I, secondEigenmatrix A E i (ordJ j) =
      q.eval (secondEigenmatrix A E i (ordJ ⟨1, Nat.succ_lt_succ hd⟩))

/-- Definitional unfolding of `IsQPolynomialOrder`. -/
lemma isQPolynomialOrder_def {d : ℕ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (ordJ : Fin (d + 1) ≃ J) : hE.IsQPolynomialOrder ordJ ↔ ordJ 0 = j₀ ∧
      ∀ hd : 0 < d, ∀ j : Fin (d + 1), ∃ q : Polynomial ℂ, q.natDegree = j.val ∧ ∀ i : I,
        secondEigenmatrix A E i (ordJ j) =
          q.eval (secondEigenmatrix A E i (ordJ ⟨1, Nat.succ_lt_succ hd⟩)) := Iff.rfl

/-- Unfolding characterization of `IsQPolynomialOrder`. -/
@[simp, grind =] lemma isQPolynomialOrder_iff {d : ℕ} {hE : hA.IsPrimitiveIdempotentBasis j₀ E}
    {ordJ : Fin (d + 1) ≃ J} : hE.IsQPolynomialOrder ordJ ↔ ordJ 0 = j₀ ∧
      ∀ hd : 0 < d, ∀ j : Fin (d + 1), ∃ q : Polynomial ℂ, q.natDegree = j.val ∧ ∀ i : I,
        secondEigenmatrix A E i (ordJ j) =
          q.eval (secondEigenmatrix A E i (ordJ ⟨1, Nat.succ_lt_succ hd⟩)) := Iff.rfl

/-- Initial index under a $Q$-polynomial ordering equals `j₀`. -/
lemma isQPolynomialOrder_j₀ {d : ℕ} {hE : hA.IsPrimitiveIdempotentBasis j₀ E}
    {ordJ : Fin (d + 1) ≃ J} (hQ : hE.IsQPolynomialOrder ordJ) : ordJ 0 = j₀ := hQ.1

/-- For `d = 0`, any ordering sending `0 ↦ j₀` yields a $Q$-polynomial structure. -/
lemma isQPolynomialOrder_zero (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (ordJ : Fin 1 ≃ J)
    (h0 : ordJ 0 = j₀) : hE.IsQPolynomialOrder ordJ :=
  ⟨h0, fun hd ↦ absurd hd (Nat.lt_irrefl 0)⟩

/-- Exact-degree polynomial witness for column `ordJ j` of `secondEigenmatrix` when `0 < d`. -/
lemma IsQPolynomialOrder.exists_poly {d : ℕ} {hE : hA.IsPrimitiveIdempotentBasis j₀ E}
    {ordJ : Fin (d + 1) ≃ J} (hQ : hE.IsQPolynomialOrder ordJ) (hd : 0 < d) (j : Fin (d + 1)) :
    ∃ q : Polynomial ℂ, q.natDegree = j.val ∧ ∀ i : I, secondEigenmatrix A E i (ordJ j) =
      q.eval (secondEigenmatrix A E i (ordJ ⟨1, Nat.succ_lt_succ hd⟩)) := hQ.2 hd j

/-- Hadamard evaluation of `q` on `|X| • E j` expands in `(A i)` with coeffs `q(Q_{i, j})`. -/
theorem hadamardAeval_smul_idempotent (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J)
    (q : Polynomial ℂ) : hadamardAeval ((Fintype.card X : ℂ) • E j) q =
      ∑ i : I, q.eval (secondEigenmatrix A E i j) • A i := by
  have hEj : (Fintype.card X : ℂ) • E j = ∑ i : I, secondEigenmatrix A E i j • A i := by
    rw [hE.idempotent_eq_sum_secondEigenmatrix j, smul_smul, mul_inv_cancel₀ (card_ne_zero hA),
      one_smul]
  have hpow : ∀ n, hadamardPow ((Fintype.card X : ℂ) • E j) n =
      ∑ i : I, (secondEigenmatrix A E i j ^ n) • A i := Nat.rec
    (by simpa using hA.sum_eq_allOnes.symm)
    fun _ ih ↦ by rw [hadamardPow_succ, ih, hEj, hA.hadamard_sum_adj]; simp [pow_succ]
  rw [hadamardAeval_def, Polynomial.sum_def]; simp_rw [hpow, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; simp [← Finset.sum_smul, Polynomial.eval_eq_sum, Polynomial.sum_def]

/-- `E` is $Q$-polynomial iff `|X| • E (ordJ j)` is a degree-`j` Hadamard poly in `|X| • E₁`. -/
theorem isQPolynomialOrder_iff_exists_hadamardAeval {d : ℕ}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (ordJ : Fin (d + 1) ≃ J) :
    hE.IsQPolynomialOrder ordJ ↔ ordJ 0 = j₀ ∧ ∀ hd : 0 < d, ∀ j : Fin (d + 1),
      ∃ q : Polynomial ℂ, q.natDegree = j.val ∧ (Fintype.card X : ℂ) • E (ordJ j) =
        hadamardAeval ((Fintype.card X : ℂ) • E (ordJ ⟨1, Nat.succ_lt_succ hd⟩)) q := by
  refine and_congr_right fun _ ↦ forall_congr' fun hd ↦ forall_congr' fun j ↦
    exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  rw [hE.idempotent_eq_sum_secondEigenmatrix (ordJ j), smul_smul, mul_inv_cancel₀ (card_ne_zero hA),
    one_smul, hE.hadamardAeval_smul_idempotent]
  exact ⟨fun hc ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hc i],
    eq_of_sum_smul_eq hA.linearIndependent⟩

private lemma aeval_sum_dualIdempotent (hA : IsAssociationScheme i₀ A) (v₀ : X) (c : I → ℂ)
    (q : Polynomial ℂ) : Polynomial.aeval (∑ i : I, c i • dualIdempotent A v₀ i) q =
      ∑ i : I, q.eval (c i) • dualIdempotent A v₀ i := by
  classical
  have hpow : ∀ n, (∑ i : I, c i • dualIdempotent A v₀ i) ^ n =
      ∑ i : I, (c i ^ n) • dualIdempotent A v₀ i := Nat.rec
    (by simp [hA.sum_dualIdempotent_eq_one v₀]) fun _ ih ↦ by
      rw [pow_succ, ih, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hA.dualIdempotent_mul_eq v₀]
      rw [Finset.sum_eq_single i (fun _ _ hr ↦ by simp [Ne.symm hr]) (by simp)]; simp [pow_succ]
  rw [aeval_eq_sum_range _ (Nat.lt_succ_self _)]; simp_rw [hpow, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; simp [← Finset.sum_smul, Polynomial.eval_eq_sum_range]

/-- `E` is $Q$-polynomial iff `dualAdj E v₀ (ordJ j)` is a degree-`j` polynomial in `A₁^*`. -/
theorem isQPolynomialOrder_iff_exists_dualAdj_aeval {d : ℕ}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) (ordJ : Fin (d + 1) ≃ J) :
    hE.IsQPolynomialOrder ordJ ↔ ordJ 0 = j₀ ∧ ∀ hd : 0 < d, ∀ j : Fin (d + 1),
      ∃ q : Polynomial ℂ, q.natDegree = j.val ∧ dualAdj E v₀ (ordJ j) =
        Polynomial.aeval (dualAdj E v₀ (ordJ ⟨1, Nat.succ_lt_succ hd⟩)) q := by
  refine and_congr_right fun _ ↦ forall_congr' fun hd ↦ forall_congr' fun j ↦
    exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  rw [hE.dualAdj_eq_sum_secondEigenmatrix v₀ (ordJ j),
    hE.dualAdj_eq_sum_secondEigenmatrix v₀ (ordJ ⟨1, Nat.succ_lt_succ hd⟩),
    aeval_sum_dualIdempotent hA v₀]
  exact ⟨fun hc ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hc i],
    eq_of_sum_smul_eq (hA.linearIndependent_dualIdempotent v₀)⟩

/-- Under `IsQPolynomialOrder`, `dualAdj E v₀ (ordJ j)` is a degree-`j` polynomial in `A₁^*`. -/
theorem IsQPolynomialOrder.dualAdj_eq_aeval {d : ℕ} {hE : hA.IsPrimitiveIdempotentBasis j₀ E}
    {ordJ : Fin (d + 1) ≃ J} (hQ : hE.IsQPolynomialOrder ordJ) (v₀ : X) (hd : 0 < d)
    (j : Fin (d + 1)) : ∃ q : Polynomial ℂ, q.natDegree = j.val ∧ dualAdj E v₀ (ordJ j) =
      Polynomial.aeval (dualAdj E v₀ (ordJ ⟨1, Nat.succ_lt_succ hd⟩)) q :=
  ((hE.isQPolynomialOrder_iff_exists_dualAdj_aeval v₀ ordJ).mp hQ).2 hd j

end IsAssociationScheme.IsPrimitiveIdempotentBasis
end DefinitionsAndHadamard

section KreinMatrixAndTridiagonal
namespace AssociationScheme
/-- The $j$-th Krein matrix $L_j^*$ with entries $(L_j^*)_{\ell, r} = q_{j r}^\ell$. -/
noncomputable def kreinMatrix {X J : Type*} [Fintype X] (E : J → Matrix X X ℂ) (j : J) :
    Matrix J J ℂ := Matrix.of fun l r ↦ kreinParam E j r l

/-- Definitional unfolding of `AssociationScheme.kreinMatrix`. -/
lemma kreinMatrix_def {X J : Type*} [Fintype X] (E : J → Matrix X X ℂ) (j : J) :
    kreinMatrix E j = Matrix.of fun l r ↦ kreinParam E j r l := by rfl

/-- Entrywise evaluation of `AssociationScheme.kreinMatrix`. -/
@[simp, grind =] lemma kreinMatrix_apply {X J : Type*} [Fintype X]
    (E : J → Matrix X X ℂ) (j l r : J) : kreinMatrix E j l r = kreinParam E j r l := by rfl
end AssociationScheme

private lemma pow_mem_span_of_poly {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ} (hd : 0 < d)
    {B : Fin (d + 1) → Matrix X X ℂ} (hne : ∀ r, B r ≠ 0) (hpoly : ∀ r : Fin (d + 1),
      ∃ p : Polynomial ℂ, p.natDegree = r.val ∧
        B r = Polynomial.aeval (B ⟨1, Nat.succ_lt_succ hd⟩) p) :
    ∀ n ≤ d, B ⟨1, Nat.succ_lt_succ hd⟩ ^ n ∈
      Submodule.span ℂ (B '' {s : Fin (d + 1) | s.val ≤ n}) := by
  let B₁ := B ⟨1, Nat.succ_lt_succ hd⟩; intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnd; let rn : Fin (d + 1) := ⟨n, Nat.lt_succ_of_le hnd⟩
    obtain ⟨pn, hdn, hpe⟩ := hpoly rn; have hdn' : pn.natDegree = n := by simpa [rn] using hdn
    have hcn : pn.coeff n ≠ 0 :=
      hdn' ▸ Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ hne rn (by rw [hpe, h0, map_zero])
    rw [show B₁ ^ n = (pn.coeff n)⁻¹ • (B rn - ∑ m ∈ Finset.range n, pn.coeff m • B₁ ^ m) by
      rw [hpe, aeval_eq_sum_range B₁ (hdn' ▸ Nat.lt_succ_self n), hdn', Finset.sum_range_succ,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hcn, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨rn, by simp [rn],
      rfl⟩) (Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.span_mono
        (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, le_trans hs (Finset.mem_range.mp hm).le, rfl⟩)
        (ih m (Finset.mem_range.mp hm) (by have := Finset.mem_range.mp hm; omega)))))

private lemma coeff_eq_zero_of_mem_span_image {V ι : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℂ V] {B : ι → V} (hlin : LinearIndependent ℂ B) {s : Set ι} {c : ι → ℂ}
    (hmem : (∑ i, c i • B i) ∈ Submodule.span ℂ (B '' s)) {l : ι} (hl : l ∉ s) : c l = 0 := by
  classical
  obtain ⟨t, ht, g, hg⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hmem
  let g' : ι → ℂ := fun u ↦ if hu : u ∈ t then g ⟨u, hu⟩ else 0
  have hg' : ∑ u, g' u • B u = ∑ i, c i • B i :=
    (Finset.sum_subset (Finset.subset_univ t) (fun _ _ hu ↦ by simp [g', hu])).symm.trans
      ((Finset.sum_attach t (fun u ↦ g' u • B u)).symm.trans
        ((Finset.sum_congr rfl fun _ _ ↦ by simp [g']).trans hg))
  simpa [g', show l ∉ t from fun h ↦ hl (ht h)] using (eq_of_sum_smul_eq hlin hg' l).symm

private lemma poly_iff_isIrredTridiagonal_of_rec {X : Type*} [Fintype X] [DecidableEq X]
    {d : ℕ} (hd : 0 < d) {B : Fin (d + 1) → Matrix X X ℂ} (hlin : LinearIndependent ℂ B)
    (hB0 : B 0 = 1) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (hmul : ∀ r : Fin (d + 1), B ⟨1, Nat.succ_lt_succ hd⟩ * B r = ∑ l, M l r • B l)
    (c : Fin (d + 1) → ℂ) (hc : ∀ r, c r ≠ 0) (hrec : ∀ l r, c l * M l r = c r * M r l) :
    (∀ r : Fin (d + 1), ∃ p : Polynomial ℂ, p.natDegree = r.val ∧
      B r = Polynomial.aeval (B ⟨1, Nat.succ_lt_succ hd⟩) p) ↔ M.IsIrredTridiagonal := by
  classical
  let B₁ := B ⟨1, Nat.succ_lt_succ hd⟩; have hne : ∀ r, B r ≠ 0 := fun r ↦ hlin.ne_zero r
  constructor
  · intro hpoly; have hpow := pow_mem_span_of_poly hd hne hpoly
    have hza : ∀ l r : Fin (d + 1), r.val + 1 < l.val → M l r = 0 := fun l r _ ↦ by
      obtain ⟨pr, hpr_d, hpr_e⟩ := hpoly r
      have hpr0 : pr ≠ 0 := fun h0 ↦ hne r (by rw [hpr_e, h0, map_zero])
      refine coeff_eq_zero_of_mem_span_image hlin (s := {s : Fin (d + 1) | s.val ≤ r.val + 1})
        (c := fun u ↦ M u r) ?_ (by change ¬(l.val ≤ r.val + 1); omega)
      rw [← hmul r, show B₁ * B r = Polynomial.aeval B₁ (Polynomial.X * pr) by simp [B₁, hpr_e],
        aeval_eq_sum_range B₁ (n := r.val + 2)
          (by rw [Polynomial.natDegree_X_mul hpr0, hpr_d]; omega)]
      exact Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.span_mono
        (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, le_trans hs
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), rfl⟩)
        (hpow m (by have := Finset.mem_range.mp hm; have := r.isLt; omega)))
    have hzb : ∀ l r : Fin (d + 1), l.val + 1 < r.val → M l r = 0 := fun l r hlr ↦
      (mul_eq_zero.mp (by rw [hrec l r, hza r l hlr, mul_zero])).resolve_left (hc l)
    have hsub : ∀ l r : Fin (d + 1), r.val + 1 = l.val → M l r ≠ 0 := fun l r hrl hM0 ↦ by
      let W := Submodule.span ℂ (B '' {s : Fin (d + 1) | s.val ≤ r.val})
      have hWm : ∀ v ∈ W, B₁ * v ∈ W := fun v hv ↦ Submodule.span_induction
        (fun _ ⟨s, hs, e⟩ ↦ e ▸ by
          rw [hmul s]; refine Submodule.sum_mem _ fun k _ ↦ ?_
          by_cases hkr : k.val ≤ r.val
          · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkr, rfl⟩)
          · have hk0 : M k s = 0 := if hsk : s.val + 1 < k.val then hza k s hsk else by
              have hs' : s.val ≤ r.val := hs
              obtain rfl : s = r := Fin.ext (by omega)
              obtain rfl : k = l := Fin.ext (by omega); exact hM0
            simp [hk0])
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [Matrix.mul_add]; exact W.add_mem ha hb)
        (fun a _ _ hv' ↦ by rw [Matrix.mul_smul]; exact W.smul_mem a hv') hv
      have hWp : ∀ m : ℕ, B₁ ^ m ∈ W := Nat.rec
        (by rw [pow_zero]; exact Submodule.subset_span ⟨0, by simp, hB0⟩)
        fun _ ihm ↦ by rw [pow_succ']; exact hWm _ ihm
      obtain ⟨pl, _, hpl⟩ := hpoly l
      have hBl : B l ∈ W := by
        rw [hpl, aeval_eq_sum_range B₁ (Nat.lt_succ_self pl.natDegree)]
        exact Submodule.sum_mem _ fun m _ ↦ W.smul_mem _ (hWp m)
      have h10 := coeff_eq_zero_of_mem_span_image hlin (c := fun u ↦ if u = l then 1 else 0)
        (by simpa using hBl) (by change ¬(l.val ≤ r.val); omega); simp at h10
    exact ⟨Matrix.isTridiagonal_iff.mpr fun l r hlr ↦ hlr.elim (hzb l r) (hza l r),
      fun i j hij hM0 ↦ hsub j i hij ((mul_eq_zero.mp
        (by rw [← hrec i j, hM0, mul_zero])).resolve_left (hc j)), hsub⟩
  · intro hM r
    let fin : ℕ → Fin (d + 1) := Fin.ofNat (d + 1)
    have hfin : ∀ {k}, k ≤ d → (fin k).val = k := fun hk ↦
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)
    have hsplit : ∀ m, m + 2 ≤ d → B (fin 1) * B (fin (m + 1)) =
        M (fin m) (fin (m + 1)) • B (fin m) + M (fin (m + 1)) (fin (m + 1)) • B (fin (m + 1)) +
          M (fin (m + 2)) (fin (m + 1)) • B (fin (m + 2)) := fun m hm ↦ by
      have h0 := hfin (by omega : m ≤ d); have h1 := hfin (by omega : m + 1 ≤ d)
      have h2 := hfin hm
      rw [show fin 1 = ⟨1, Nat.succ_lt_succ hd⟩ from Fin.ext (hfin hd), hmul,
        ← Finset.sum_subset (Finset.subset_univ {fin m, fin (m + 1), fin (m + 2)}) fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hk
          rw [hM.isTridiagonal k (fin (m + 1)) (by omega), zero_smul],
        Finset.sum_insert (by simp [Fin.ext_iff, h0, h1, h2]),
        Finset.sum_insert (by simp [Fin.ext_iff, h1, h2]), Finset.sum_singleton]; abel
    obtain ⟨p, hdeg, hpe⟩ := exists_poly_of_three_term_rec (fun n ↦ B (fin n)) hB0
      (fun m ↦ M (fin m) (fin (m + 1))) (fun m ↦ M (fin (m + 1)) (fin (m + 1)))
      (fun m ↦ M (fin (m + 2)) (fin (m + 1))) hsplit
      (fun m hm ↦ hM.subdiag_ne_zero (by rw [hfin hm, hfin (by omega)]))
      r.val (Nat.lt_succ_iff.mp r.isLt)
    exact ⟨p, hdeg, by rwa [Fin.ext (hfin (Nat.lt_succ_iff.mp r.isLt)),
      show fin 1 = ⟨1, Nat.succ_lt_succ hd⟩ from Fin.ext (hfin hd)] at hpe⟩

private lemma injective_col_of_exists_poly {α β : Type*} [Fintype β] [DecidableEq α]
    {M : Matrix α β ℂ} {N : Matrix β α ℂ} {c : ℂ} (hc : c ≠ 0)
    (hMN : M * N = c • (1 : Matrix α α ℂ)) {b₁ : β}
    (hpoly : ∀ b : β, ∃ p : Polynomial ℂ, ∀ a : α, M a b = p.eval (M a b₁)) :
    Function.Injective (fun a : α ↦ M a b₁) := by
  choose p hp using hpoly; intro a₁ a₂ h12; dsimp only at h12
  have heq : (M * N) a₁ a₁ = (M * N) a₂ a₁ := by
    simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ ↦ by rw [hp b a₁, hp b a₂, h12]
  rw [hMN, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    smul_eq_mul] at heq
  by_cases ha : a₂ = a₁
  · exact ha.symm
  · simp only [Matrix.one_apply_ne ha, mul_zero] at heq; exact absurd heq hc

private lemma aeval_mul_idempotent_of_mul_eq {X : Type*} [Fintype X] [DecidableEq X]
    {M E_j : Matrix X X ℂ} {μ : ℂ} (hME : M * E_j = μ • E_j) (p : Polynomial ℂ) :
    Polynomial.aeval M p * E_j = p.eval μ • E_j := by
  have hpow : ∀ m, M ^ m * E_j = μ ^ m • E_j := fun m ↦ Nat.rec (by simp) (fun _ ihm ↦ by
    rw [pow_succ', Matrix.mul_assoc, ihm, Matrix.mul_smul, hME, smul_smul, pow_succ]) m
  rw [aeval_eq_sum_range M (Nat.lt_succ_self _), Matrix.sum_mul]
  simp [hpow, smul_smul, ← Finset.sum_smul, Polynomial.eval_eq_sum_range]

variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype J]
  {i₀ : I} {A : I → Matrix X X ℂ}

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis
variable {hA : IsAssociationScheme i₀ A} [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}

/-- The trivial Krein matrix is the identity matrix: $L_{j_0}^* = I_J$. -/
lemma kreinMatrix_j₀ (hE : hA.IsPrimitiveIdempotentBasis j₀ E) : kreinMatrix E j₀ = 1 := by
  ext l r; by_cases h : r = l
  · subst h; simp [hE.kreinParam_j₀_left]
  · simp [hE.kreinParam_j₀_left, h, Ne.symm h]

/-- Entrywise product identity: $Q_{i, j} Q_{i, r} = \sum_\ell q_{j r}^\ell Q_{i, \ell}$. -/
theorem secondEigenmatrix_mul_eq_sum_kreinParam (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    (i : I) (j r : J) : secondEigenmatrix A E i j * secondEigenmatrix A E i r =
      ∑ l : J, kreinParam E j r l * secondEigenmatrix A E i l := by
  obtain ⟨v₀⟩ := hA.nonempty_vertex
  have hm := congr_arg (dualIdempotent A v₀ i * ·) (hE.dualAdj_mul_eq_sum_kreinParam v₀ j r)
  simp only [← Matrix.mul_assoc, hE.dualIdempotent_mul_dualAdj, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.mul_smul, smul_smul, ← Finset.sum_smul] at hm
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero, hm] :
    (secondEigenmatrix A E i j * secondEigenmatrix A E i r -
      ∑ l : J, kreinParam E j r l * secondEigenmatrix A E i l) •
      dualIdempotent A v₀ i = 0)).resolve_right (hA.dualIdempotent_ne_zero v₀ i))

/-- Dual eigenmatrix equation for Krein matrices: $Q L_j^* = \mathrm{diag}(Q_{\cdot, j})\,Q$. -/
theorem secondEigenmatrix_mul_kreinMatrix [DecidableEq I]
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) : secondEigenmatrix A E * kreinMatrix E j =
      Matrix.diagonal (fun i ↦ secondEigenmatrix A E i j) * secondEigenmatrix A E := by
  ext i r; rw [Matrix.mul_apply, Matrix.diagonal_mul]
  exact (Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]).trans
    (hE.secondEigenmatrix_mul_eq_sum_kreinParam i j r).symm

/-- Left eigenmatrix equation for Krein matrices: $L_j^* P = P\,\mathrm{diag}(Q_{\cdot, j})$. -/
theorem kreinMatrix_mul_firstEigenmatrix [DecidableEq I]
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) : kreinMatrix E j * firstEigenmatrix A E =
      firstEigenmatrix A E * Matrix.diagonal (fun i ↦ secondEigenmatrix A E i j) := by
  have h := congr_arg (fun M ↦ firstEigenmatrix A E * M * firstEigenmatrix A E)
    (hE.secondEigenmatrix_mul_kreinMatrix j)
  rw [← Matrix.mul_assoc (firstEigenmatrix A E), hE.firstEigenmatrix_mul_secondEigenmatrix,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hE.secondEigenmatrix_mul_firstEigenmatrix, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul] at h
  exact smul_right_injective (Matrix J I ℂ) (card_ne_zero hA) h

/-- Linear independence of the dual adjacency matrices $(A_j^*(v_0))_{j \in J}$. -/
lemma linearIndependent_dualAdj (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (v₀ : X) :
    LinearIndependent ℂ (dualAdj E v₀) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hrow : secondEigenmatrix A E *ᵥ c = 0 := funext fun i ↦ by
    have hm := congr_arg (dualIdempotent A v₀ i * ·) hc
    simp only [Matrix.mul_sum, Matrix.mul_smul, hE.dualIdempotent_mul_dualAdj, smul_smul,
      ← Finset.sum_smul, Matrix.mul_zero] at hm
    simpa [Matrix.mulVec, dotProduct, mul_comm] using
      (smul_eq_zero.mp hm).resolve_right (hA.dualIdempotent_ne_zero v₀ i)
  have hvec := congr_arg (firstEigenmatrix A E *ᵥ ·) hrow
  rw [Matrix.mulVec_mulVec, hE.firstEigenmatrix_mul_secondEigenmatrix, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hvec
  exact (_root_.mul_eq_zero.mp (congr_fun hvec j)).resolve_left (card_ne_zero hA)

/-- Multiplicative law for Krein matrices: $L_i^* L_j^* = \sum_s q_{ij}^s L_s^*$. -/
theorem kreinMatrix_mul (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i j : J) :
    kreinMatrix E i * kreinMatrix E j = ∑ s : J, kreinParam E i j s • kreinMatrix E s := by
  classical
  have hQ : secondEigenmatrix A E * (kreinMatrix E i * kreinMatrix E j) =
      secondEigenmatrix A E * ∑ s : J, kreinParam E i j s • kreinMatrix E s := by
    rw [← Matrix.mul_assoc, hE.secondEigenmatrix_mul_kreinMatrix i, Matrix.mul_assoc,
      hE.secondEigenmatrix_mul_kreinMatrix j, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
      Matrix.mul_sum]; simp_rw [Matrix.mul_smul, hE.secondEigenmatrix_mul_kreinMatrix]
    ext a r; rw [Matrix.diagonal_mul, Matrix.sum_apply,
      hE.secondEigenmatrix_mul_eq_sum_kreinParam a i j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]; ring
  have hP := congr_arg (firstEigenmatrix A E * ·) hQ
  simp only [← Matrix.mul_assoc, hE.firstEigenmatrix_mul_secondEigenmatrix, Matrix.smul_mul,
    Matrix.one_mul] at hP
  exact smul_right_injective (Matrix J J ℂ) (card_ne_zero hA) hP
end IsAssociationScheme.IsPrimitiveIdempotentBasis

namespace IsSymmAssociationScheme
/-- **P-polynomial tridiagonal characterization**: for `0 < d`, `hsym` is $P$-polynomial for
`ord` iff `ord 0 = i₀` and `(intersectionMatrix A (ord 1)).submatrix ord ord` is irred. -/
theorem isPPolynomial_iff_isIrredTridiagonal_intersectionMatrix {d : ℕ}
    (hsym : IsSymmAssociationScheme i₀ A) (hd : 0 < d) (ord : Fin (d + 1) ≃ I) :
    hsym.IsPPolynomial ord ↔ ord 0 = i₀ ∧ ((intersectionMatrix A
      (ord ⟨1, Nat.succ_lt_succ hd⟩)).submatrix ord ord).IsIrredTridiagonal := by
  classical
  let i₁ := ord ⟨1, Nat.succ_lt_succ hd⟩; refine and_congr_right fun h0 ↦ ?_
  have hiff := poly_iff_isIrredTridiagonal_of_rec hd
    (hsym.1.linearIndependent.comp ord ord.injective)
    (by dsimp only [Function.comp_apply]; rw [h0, hsym.1.apply_i₀])
    ((intersectionMatrix A i₁).submatrix ord ord)
    (fun r ↦ by
      dsimp only [Function.comp_apply]
      rw [hsym.1.mul_eq_sum_intersectionNumber,
        ← Equiv.sum_comp ord fun k ↦ (intersectionNumber A i₁ (ord r) k : ℂ) • A k]
      simp)
    (fun r ↦ (valency A (ord r) : ℂ))
    (fun r ↦ Nat.cast_ne_zero.mpr (hsym.1.valency_pos (ord r)).ne')
    fun l r ↦ by
      have hr := hsym.1.valency_mul_intersectionNumber_right i₁ (ord r) (ord l)
      rw [hsym.1.transposeIndex_eq_self_of_isSymm (hsym.isSymm _)] at hr
      simpa using congr_arg (Nat.cast : ℕ → ℂ) hr
  exact ⟨fun h ↦ hiff.mp (h hd), fun h _ ↦ hiff.mpr h⟩

/-- Under `IsPPolynomial` (`0 < d`), `(intersectionMatrix A (ord 1)).submatrix ord ord` is irred. -/
theorem IsPPolynomial.isIrredTridiagonal_intersectionMatrix {d : ℕ}
    {hsym : IsSymmAssociationScheme i₀ A} {ord : Fin (d + 1) ≃ I}
    (hp : hsym.IsPPolynomial ord) (hd : 0 < d) :
    ((intersectionMatrix A (ord ⟨1, Nat.succ_lt_succ hd⟩)).submatrix ord ord).IsIrredTridiagonal :=
  ((hsym.isPPolynomial_iff_isIrredTridiagonal_intersectionMatrix hd ord).mp hp).2

/-- Under `IsPPolynomial` (`0 < d`), column `P · (ord r)` is a polynomial in `P · (ord 1)`. -/
theorem IsPPolynomial.exists_poly_firstEigenmatrix {d : ℕ}
    {hsym : IsSymmAssociationScheme i₀ A} {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord)
    [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) (hd : 0 < d)
    (r : Fin (d + 1)) : ∃ p : Polynomial ℂ, p.natDegree = r.val ∧
      ∀ j : J, firstEigenmatrix A E j (ord r) =
        p.eval (firstEigenmatrix A E j (ord ⟨1, Nat.succ_lt_succ hd⟩)) := by
  obtain ⟨p, hdeg, hAeq⟩ := hp.exists_poly hd r; refine ⟨p, hdeg, fun j ↦ ?_⟩
  have hdiff : (firstEigenmatrix A E j (ord r) -
      p.eval (firstEigenmatrix A E j (ord ⟨1, Nat.succ_lt_succ hd⟩))) • E j = 0 := by
    rw [sub_smul, sub_eq_zero, ← hE.adj_mul_idempotent _ j, hAeq]
    exact aeval_mul_idempotent_of_mul_eq (hE.adj_mul_idempotent _ j) p
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (hE.ne_zero j))

/-- Under `IsPPolynomial` (`0 < d`), the eigenvalues `(P_{j, ord 1})_{j ∈ J}` are distinct. -/
theorem IsPPolynomial.injective_firstEigenmatrix {d : ℕ}
    {hsym : IsSymmAssociationScheme i₀ A} {ord : Fin (d + 1) ≃ I} (hp : hsym.IsPPolynomial ord)
    [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) (hd : 0 < d) :
    Function.Injective (fun j : J ↦ firstEigenmatrix A E j (ord ⟨1, Nat.succ_lt_succ hd⟩)) :=
  injective_col_of_exists_poly
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hsym.1.nonempty_vertex).ne')
    hE.firstEigenmatrix_mul_secondEigenmatrix fun i ↦ by
      obtain ⟨p, _, hp_eq⟩ := hp.exists_poly_firstEigenmatrix hE hd (ord.symm i)
      exact ⟨p, fun j ↦ by simpa using hp_eq j⟩
end IsSymmAssociationScheme

namespace IsAssociationScheme.IsPrimitiveIdempotentBasis
/-- **Q-polynomial tridiagonal characterization**: for `0 < d` and symmetric `hsym`, `E` is
$Q$-polynomial for `ordJ` iff `ordJ 0 = j₀` and `kreinMatrix E (ordJ 1)` submatrix is irred. -/
theorem isQPolynomialOrder_iff_isIrredTridiagonal_kreinMatrix {d : ℕ}
    (hsym : IsSymmAssociationScheme i₀ A) [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) (hd : 0 < d)
    (ordJ : Fin (d + 1) ≃ J) : hE.IsQPolynomialOrder ordJ ↔ ordJ 0 = j₀ ∧ ((kreinMatrix E
      (ordJ ⟨1, Nat.succ_lt_succ hd⟩)).submatrix ordJ ordJ).IsIrredTridiagonal := by
  classical
  let j₁ := ordJ ⟨1, Nat.succ_lt_succ hd⟩; obtain ⟨v₀⟩ := hsym.1.nonempty_vertex
  rw [hE.isQPolynomialOrder_iff_exists_dualAdj_aeval v₀ ordJ]; refine and_congr_right fun h0 ↦ ?_
  have hiff := poly_iff_isIrredTridiagonal_of_rec hd ((hE.linearIndependent_dualAdj v₀).comp ordJ
    ordJ.injective) (by dsimp only [Function.comp_apply]; rw [h0, hE.dualAdj_j₀_eq_one v₀])
    ((kreinMatrix E j₁).submatrix ordJ ordJ)
    (fun r ↦ by
      dsimp only [Function.comp_apply]
      rw [hE.dualAdj_mul_eq_sum_kreinParam v₀,
        ← Equiv.sum_comp ordJ fun u ↦ kreinParam E j₁ (ordJ r) u • dualAdj E v₀ u]; simp)
    (fun r ↦ (AssociationScheme.multiplicity (E (ordJ r)) : ℂ))
    (fun r ↦ Nat.cast_ne_zero.mpr (hE.multiplicity_pos (ordJ r)).ne') fun l r ↦ by
      simpa using hE.multiplicity_mul_kreinParam_of_isSymm hsym j₁ (ordJ r) (ordJ l)
  exact ⟨fun h ↦ hiff.mp (h hd), fun h _ ↦ hiff.mpr h⟩

/-- Under `IsQPolynomialOrder` (`0 < d`), `(kreinMatrix E (ordJ 1)).submatrix ordJ ordJ` is irred.
-/
theorem IsQPolynomialOrder.isIrredTridiagonal_kreinMatrix {d : ℕ}
    (hsym : IsSymmAssociationScheme i₀ A) [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ}
    {hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E} {ordJ : Fin (d + 1) ≃ J}
    (hQ : hE.IsQPolynomialOrder ordJ) (hd : 0 < d) :
    ((kreinMatrix E (ordJ ⟨1, Nat.succ_lt_succ hd⟩)).submatrix ordJ ordJ).IsIrredTridiagonal :=
  ((isQPolynomialOrder_iff_isIrredTridiagonal_kreinMatrix hsym hE hd ordJ).mp hQ).2

/-- Under `IsQPolynomialOrder` (`0 < d`), dual eigenvalues `(Q_{i, ordJ 1})_{i ∈ I}` are distinct.
-/
theorem IsQPolynomialOrder.injective_secondEigenmatrix {d : ℕ} {hA : IsAssociationScheme i₀ A}
    [DecidableEq J] {j₀ : J} {E : J → Matrix X X ℂ} {hE : hA.IsPrimitiveIdempotentBasis j₀ E}
    {ordJ : Fin (d + 1) ≃ J} (hQ : hE.IsQPolynomialOrder ordJ) (hd : 0 < d) :
    Function.Injective (fun i : I ↦ secondEigenmatrix A E i (ordJ ⟨1, Nat.succ_lt_succ hd⟩)) := by
  classical
  exact injective_col_of_exists_poly (card_ne_zero hA) hE.secondEigenmatrix_mul_firstEigenmatrix
    fun j ↦ by
      obtain ⟨q, _, hq⟩ := hQ.exists_poly hd (ordJ.symm j); exact ⟨q, fun i ↦ by simpa using hq i⟩
end IsAssociationScheme.IsPrimitiveIdempotentBasis
end KreinMatrixAndTridiagonal

section ConcreteWitnesses
namespace AssociationScheme

/-- Positive witness: `completeSchemeAdj X` is $P$-polynomial for `Equiv.refl`. -/
theorem isPPolynomial_completeSchemeAdj (X : Type*) [Fintype X] [DecidableEq X] [Nontrivial X] :
    (isSymmAssociationScheme_completeSchemeAdj X).IsPPolynomial (Equiv.refl (Fin 2)) := by
  refine ⟨rfl, fun _ r ↦ ?_⟩; fin_cases r
  · exact ⟨1, Polynomial.natDegree_one, by simp⟩
  · exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp⟩

/-- Positive witness: `completeSchemeIdempotent X` is $Q$-polynomial for `Equiv.refl`. -/
theorem isQPolynomialOrder_completeSchemeIdempotent (X : Type*) [Fintype X] [DecidableEq X]
    [Nontrivial X] :
    (isPrimitiveIdempotentBasis_completeSchemeIdempotent X).IsQPolynomialOrder
      (Equiv.refl (Fin 2)) := by
  refine ⟨rfl, fun _ j ↦ ?_⟩; fin_cases j
  · refine ⟨1, Polynomial.natDegree_one, fun i ↦ ?_⟩; rw [Polynomial.eval_one, Equiv.refl_apply]
    have hQ := secondEigenmatrix_completeScheme X; have hP := firstEigenmatrix_completeScheme X
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [congr_fun (congr_fun hQ 0) 0, hP.1]
    · rw [congr_fun (congr_fun hQ 1) 0, hP.2.2.1]
  · exact ⟨Polynomial.X, Polynomial.natDegree_X, fun i ↦ by simp⟩

private lemma natDegree_half_X_sq_sub_one :
    (Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree = 2 := by
  have hc : (Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X ^ 2 : Polynomial ℂ).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 _ (by norm_num)
  exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_one, hc]; decide)).trans hc

/-- Positive witness: `cycleFourSchemeAdj` ($H(2, 2)$) is $P$-polynomial for `Equiv.refl`. -/
theorem isPPolynomial_cycleFourSchemeAdj :
    isSymmAssociationScheme_cycleFourSchemeAdj.IsPPolynomial (Equiv.refl (Fin 3)) := by
  have hA := isSymmAssociationScheme_cycleFourSchemeAdj.1
  have hE := isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent
  obtain ⟨_, h01, h02, _, h11, h12, _, h21, h22⟩ := firstEigenmatrix_cycleFourScheme
  have hsq : cycleFourSchemeAdj 1 * cycleFourSchemeAdj 1 =
      (2 : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) + (2 : ℂ) • cycleFourSchemeAdj 2 := by
    conv_lhs => rw [hE.adj_eq_sum_firstEigenmatrix 1, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hE.mul_eq, smul_ite, smul_zero,
      smul_smul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hE.sum_eq_one, hE.adj_eq_sum_firstEigenmatrix 2, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]; simp only [Fin.isValue, h01, h11, h21, h02, h12, h22]; module
  refine ⟨rfl, fun _ r ↦ ?_⟩; fin_cases r
  · exact ⟨1, Polynomial.natDegree_one, by simp [hA.apply_i₀]⟩
  · exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp⟩
  · refine ⟨Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X ^ 2 - 1, natDegree_half_X_sq_sub_one, ?_⟩
    have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl; have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    simp only [Equiv.refl_apply, h1, h2, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, pow_two, hsq]; module

/-- Positive witness: `cycleFourSchemeIdempotent` ($H(2, 2)$) is $Q$-polynomial (`Equiv.refl`). -/
theorem isQPolynomialOrder_cycleFourSchemeIdempotent :
    isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.IsQPolynomialOrder
      (Equiv.refl (Fin 3)) := by
  have hQ : ∀ i j : Fin 3, secondEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent i j =
      firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent i j := fun i j ↦
    congr_fun (congr_fun isFormallySelfDual_cycleFourScheme.symm i) j
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := firstEigenmatrix_cycleFourScheme
  have h1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl; have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  refine ⟨rfl, fun _ j ↦ ?_⟩; fin_cases j
  · refine ⟨1, Polynomial.natDegree_one, fun i ↦ ?_⟩; rw [Polynomial.eval_one, Equiv.refl_apply]
    fin_cases i <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hQ, h00, h10, h20]
  · exact ⟨Polynomial.X, Polynomial.natDegree_X, fun i ↦ by simp⟩
  · refine ⟨Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X ^ 2 - 1, natDegree_half_X_sq_sub_one,
      fun i ↦ ?_⟩
    rw [Equiv.refl_apply, Equiv.refl_apply, h1, h2]; fin_cases i <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hQ, h01, h11, h21, h02, h12, h22,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] <;> norm_num

/-- Negative witness: swapping `1` and `2` of `cycleFourSchemeAdj` breaks `IsPPolynomial`. -/
theorem not_isPPolynomial_cycleFourSchemeAdj_swap :
    ¬ (isSymmAssociationScheme_cycleFourSchemeAdj.reindex (j₀ := 0) (Equiv.swap (1 : Fin 3) 2)
        (by decide)).IsPPolynomial (Equiv.refl (Fin 3)) := by
  intro hp
  have hbm : (isSymmAssociationScheme_cycleFourSchemeAdj.reindex (j₀ := 0)
      (Equiv.swap (1 : Fin 3) 2) (by decide)).1.boseMesnerSubmodule =
      isSymmAssociationScheme_cycleFourSchemeAdj.1.boseMesnerSubmodule := by
    simp [IsAssociationScheme.boseMesnerSubmodule_def, Set.range_comp]
  have hE' : (isSymmAssociationScheme_cycleFourSchemeAdj.reindex (j₀ := 0)
      (Equiv.swap (1 : Fin 3) 2) (by decide)).1.IsPrimitiveIdempotentBasis 0
      cycleFourSchemeIdempotent := by
    rw [IsAssociationScheme.isPrimitiveIdempotentBasis_iff, hbm]
    exact isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent
  have h02 : firstEigenmatrix (cycleFourSchemeAdj ∘ Equiv.swap (1 : Fin 3) 2)
      cycleFourSchemeIdempotent 0 1 = firstEigenmatrix
      (cycleFourSchemeAdj ∘ Equiv.swap (1 : Fin 3) 2) cycleFourSchemeIdempotent 2 1 := by
    simp only [firstEigenmatrix_apply, Function.comp_apply, Equiv.swap_apply_left]
    change firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 0 2 =
      firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent 2 2
    rw [firstEigenmatrix_cycleFourScheme.2.2.1, firstEigenmatrix_cycleFourScheme.2.2.2.2.2.2.2.2]
  exact absurd (hp.injective_firstEigenmatrix hE' (by decide : 0 < 2) h02) (by decide)

/-- Negative witness: swapping `1` and `2` of `cycleFourSchemeIdempotent` breaks
`IsQPolynomialOrder`. -/
theorem not_isQPolynomialOrder_cycleFourSchemeIdempotent_swap :
    ¬ (isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent.reindex (k₀ := 0)
        (Equiv.swap (1 : Fin 3) 2) (by decide)).IsQPolynomialOrder
        (Equiv.refl (Fin 3)) := by
  intro hQ
  have h02 : secondEigenmatrix cycleFourSchemeAdj (cycleFourSchemeIdempotent ∘
      Equiv.swap (1 : Fin 3) 2) 0 1 = secondEigenmatrix cycleFourSchemeAdj
      (cycleFourSchemeIdempotent ∘ Equiv.swap (1 : Fin 3) 2) 2 1 := by
    simp only [secondEigenmatrix_reindex, Equiv.swap_apply_left]
    rw [congr_fun (congr_fun isFormallySelfDual_cycleFourScheme.symm 0) 2,
      congr_fun (congr_fun isFormallySelfDual_cycleFourScheme.symm 2) 2,
      firstEigenmatrix_cycleFourScheme.2.2.1, firstEigenmatrix_cycleFourScheme.2.2.2.2.2.2.2.2]
  exact absurd (hQ.injective_secondEigenmatrix (by decide : 0 < 2) h02) (by decide)

end AssociationScheme
end ConcreteWitnesses
