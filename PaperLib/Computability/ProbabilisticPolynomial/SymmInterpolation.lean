module

public import PaperLib.Computability.ProbabilisticPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Data.Nat.Factorial.SuperFactorial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular-Basis Vandermonde Determinants and Consecutive-Weight Symmetric Interpolation

Develops the algebraic interpolation machinery on consecutive Hamming-weight slices of the Boolean
hypercube $\{0, 1\}^\iota$ over arbitrary commutative rings:

- **Triangular-degree generalized Vandermonde determinant**: `Computability.polyEvalMatrix` and
  `Computability.det_polyEvalMatrix_eq_prod_coeff_mul_vandermonde`, proving that for any sequence
  of univariate polynomials $P_0, \dots, P_{r-1} \in R[X]$ with $\deg(P_j) \le j$ and evaluation
  nodes $x_0, \dots, x_{r-1} \in R$,
  $$\det\bigl(P_j(x_i)\bigr)_{0 \le i, j < r}
    = \Bigl(\prod_{j=0}^{r-1} [X^j] P_j\Bigr) \prod_{0 \le i < j < r} (x_j - x_i).$$
- **Unimodular consecutive binomial matrices**: `Computability.intBinomShiftMatrix` and
  `Computability.binomShiftMatrix`, proving $\det\bigl(\binom{m + i}{j}\bigr)_{0 \le i, j < r} = 1$
  over $\mathbb{Z}$ and hence over every commutative ring $R$, yielding explicit nonsingular
  inverses over $\mathbb{Z}$ and $R$.
- **Elementary symmetric hypercube evaluation**: `Computability.evalCube_esymm`,
  `Computability.totalDegree_esymm_le`, and sparse table `Computability.sparseEsymm`, establishing
  $e_j(x) = \binom{|x|}{j}$ on $\{0, 1\}^\iota$.
- **Consecutive Hamming-weight interpolation**: `Computability.weightIntervalPoly` and constructive
  sparse form `Computability.sparseWeightInterval`, constructing for any $k \in \mathbb{Z}$,
  $r \ge 1$, and target values $c : \mathbb{Z} \to R$ an $R$-linear combination of elementary
  symmetric polynomials of total degree at most $r - 1$ that evaluates to $c(|x|)$ at every
  $x \in \{0, 1\}^\iota$ with $k + 1 \le |x| \le k + r$, together with the specialized local
  threshold interpolant `Computability.localThresholdPoly`.

## Main declarations

- `Computability.polyEvalMatrix`,
  `Computability.det_polyEvalMatrix_eq_prod_coeff_mul_vandermonde`
- `Computability.intBinomShiftMatrix`, `Computability.det_intBinomShiftMatrix`,
  `Computability.binomShiftMatrix`, `Computability.det_binomShiftMatrix`
- `Computability.evalCube_esymm`, `Computability.totalDegree_esymm_le`,
  `Computability.sparseEsymm`
- `Computability.weightIntervalPoly`, `Computability.evalCube_weightIntervalPoly`,
  `Computability.totalDegree_weightIntervalPoly_le`, `Computability.sparseWeightInterval`,
  `Computability.localThresholdPoly`, `Computability.evalCube_localThresholdPoly`
-/

public section

namespace Computability

open scoped BigOperators Matrix

section TriangularVandermondeAndUnimodularity

/-- Evaluation matrix `(P j).eval (x i)` of `r` univariate polynomials at `r` points in `R`. -/
def polyEvalMatrix {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (P : Fin r → Polynomial R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ (P j).eval (x i)

/-- Definitional unfolding of `Computability.polyEvalMatrix`. -/
lemma polyEvalMatrix_def {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (P : Fin r → Polynomial R) :
    polyEvalMatrix x P = Matrix.of fun i j ↦ (P j).eval (x i) := by rfl

/-- Entrywise evaluation of `polyEvalMatrix`. -/
@[simp, grind =]
lemma polyEvalMatrix_apply {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (P : Fin r → Polynomial R) (i j : Fin r) :
    polyEvalMatrix x P i j = (P j).eval (x i) := by rfl

/-- Generalized Vandermonde determinant for triangular-degree polynomial bases: if
`(P j).natDegree ≤ j` for every `j : Fin r`, then `(polyEvalMatrix x P).det` equals the product of
diagonal coefficients `(P j).coeff j` times `∏ i, ∏ j ∈ Ioi i, (x j - x i)`. -/
theorem det_polyEvalMatrix_eq_prod_coeff_mul_vandermonde {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (P : Fin r → Polynomial R) (hdeg : ∀ j : Fin r, (P j).natDegree ≤ j) :
    (polyEvalMatrix x P).det =
      (∏ j : Fin r, (P j).coeff j) * ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [polyEvalMatrix_def,
    Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials x P hdeg,
    Matrix.det_mul, Matrix.det_vandermonde,
    Matrix.det_of_isUpperTriangular (Matrix.matrixOfPolynomials_isUpperTriangular P hdeg),
    mul_comm]
  rfl

/-- Shifted consecutive integer binomial matrix `((m + i).choose j : ℤ)` of order `r × r`. -/
def intBinomShiftMatrix (m r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j ↦ ((m + i.val).choose j.val : ℤ)

/-- Definitional unfolding of `Computability.intBinomShiftMatrix`. -/
lemma intBinomShiftMatrix_def (m r : ℕ) :
    intBinomShiftMatrix m r = Matrix.of fun i j ↦ ((m + i.val).choose j.val : ℤ) := by rfl

/-- Entrywise evaluation of `intBinomShiftMatrix`. -/
@[simp, grind =]
lemma intBinomShiftMatrix_apply (m r : ℕ) (i j : Fin r) :
    intBinomShiftMatrix m r i j = ((m + i.val).choose j.val : ℤ) := by rfl

/-- Every shifted consecutive integer binomial matrix `intBinomShiftMatrix m r` is unimodular
(`det = 1`). -/
theorem det_intBinomShiftMatrix (m r : ℕ) :
    (intBinomShiftMatrix m r).det = 1 := by
  cases r with
  | zero => simp [intBinomShiftMatrix_def]
  | succ n =>
    let x : Fin (n + 1) → ℤ := fun i ↦ (i.val : ℤ) + (m : ℤ)
    let P : Fin (n + 1) → Polynomial ℤ := fun j ↦ descPochhammer ℤ j.val
    have hpoch_det : (polyEvalMatrix x P).det = (n.superFactorial : ℤ) := by
      rw [polyEvalMatrix_def, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x P
        (fun j ↦ descPochhammer_natDegree ℤ j.val) (fun j ↦ monic_descPochhammer ℤ j.val)]
      change (Matrix.vandermonde fun i : Fin (n + 1) ↦ (i.val : ℤ) + (m : ℤ)).det = _
      rw [Matrix.det_vandermonde_add, Matrix.det_vandermonde_id_eq_superFactorial]
    have hcol : polyEvalMatrix x P =
        Matrix.of fun i j : Fin (n + 1) ↦
          (j.val.factorial : ℤ) * intBinomShiftMatrix m (n + 1) i j := by
      ext i j
      rw [polyEvalMatrix_apply, Matrix.of_apply, intBinomShiftMatrix_apply]
      have hdesc := descPochhammer_eval_eq_descFactorial ℤ (m + i.val) j.val
      push_cast at hdesc
      dsimp [x, P]
      rw [show (i.val : ℤ) + (m : ℤ) = (m : ℤ) + (i.val : ℤ) by ring, hdesc,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      rfl
    have hmul_det : (polyEvalMatrix x P).det =
        (∏ j : Fin (n + 1), (j.val.factorial : ℤ)) * (intBinomShiftMatrix m (n + 1)).det := by
      rw [hcol]
      exact Matrix.det_mul_row (fun j : Fin (n + 1) ↦ (j.val.factorial : ℤ))
        (intBinomShiftMatrix m (n + 1))
    have hprod_sf : (∏ j : Fin (n + 1), (j.val.factorial : ℤ)) = (n.superFactorial : ℤ) := by
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ (k.factorial : ℤ)) (n + 1)]
      exact_mod_cast Nat.prod_range_succ_factorial n
    have hprod_ne : (n.superFactorial : ℤ) ≠ 0 := by
      rw [← hprod_sf]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
    rw [hpoch_det, hprod_sf] at hmul_det
    exact mul_left_cancel₀ hprod_ne (hmul_det.symm.trans (mul_one _).symm)

/-- Shifted consecutive binomial matrix over an arbitrary commutative ring `R`. -/
def binomShiftMatrix (R : Type*) [CommRing R] (m r : ℕ) : Matrix (Fin r) (Fin r) R :=
  (Int.castRingHom R).mapMatrix (intBinomShiftMatrix m r)

/-- Definitional unfolding of `Computability.binomShiftMatrix`. -/
lemma binomShiftMatrix_def (R : Type*) [CommRing R] (m r : ℕ) :
    binomShiftMatrix R m r = (Int.castRingHom R).mapMatrix (intBinomShiftMatrix m r) := by rfl

/-- Entrywise evaluation of `binomShiftMatrix`. -/
@[simp, grind =]
lemma binomShiftMatrix_apply (R : Type*) [CommRing R] (m r : ℕ) (i j : Fin r) :
    binomShiftMatrix R m r i j = ((m + i.val).choose j.val : R) := by
  simp [binomShiftMatrix_def]

/-- `binomShiftMatrix R m r` has determinant `1` over every commutative ring `R`. -/
@[simp, grind =]
theorem det_binomShiftMatrix (R : Type*) [CommRing R] (m r : ℕ) :
    (binomShiftMatrix R m r).det = 1 := by
  rw [binomShiftMatrix_def, ← RingHom.map_det, det_intBinomShiftMatrix, map_one]

/-- `binomShiftMatrix R m r` has unit determinant over every commutative ring `R`. -/
lemma isUnit_det_binomShiftMatrix (R : Type*) [CommRing R] (m r : ℕ) :
    IsUnit (binomShiftMatrix R m r).det := by
  rw [det_binomShiftMatrix]; exact isUnit_one

/-- Right inverse identity for `binomShiftMatrix R m r`. -/
lemma mul_inv_binomShiftMatrix (R : Type*) [CommRing R] (m r : ℕ) :
    binomShiftMatrix R m r * (binomShiftMatrix R m r)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_binomShiftMatrix R m r)

/-- Left inverse identity for `binomShiftMatrix R m r`. -/
lemma inv_mul_binomShiftMatrix (R : Type*) [CommRing R] (m r : ℕ) :
    (binomShiftMatrix R m r)⁻¹ * binomShiftMatrix R m r = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_binomShiftMatrix R m r)

end TriangularVandermondeAndUnimodularity

section ElementarySymmetricAndWeightInterpolation

private lemma finsupp_sum_apply_aux {α M γ : Type*} [AddCommMonoid M]
    (s : Finset γ) (g : γ → α →₀ M) (a : α) :
    (∑ c ∈ s, g c) a = ∑ c ∈ s, g c a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert c₀ s hc₀ ih =>
    rw [Finset.sum_insert hc₀, Finset.sum_insert hc₀, Finsupp.coe_add, Pi.add_apply, ih]

private lemma sparseToMvPoly_finset_sum {R : Type*} [CommSemiring R] {ι γ : Type*}
    (s : Finset γ) (g : γ → Finset ι →₀ R) :
    sparseToMvPoly (∑ c ∈ s, g c) = ∑ c ∈ s, sparseToMvPoly (g c) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sparseToMvPoly_def]
  | insert c₀ s hc₀ ih =>
    rw [Finset.sum_insert hc₀, Finset.sum_insert hc₀, ← ih, sparseToMvPoly_def,
      sparseToMvPoly_def, sparseToMvPoly_def,
      Finsupp.sum_add_index' (fun _ ↦ map_zero _)
        (fun _ _ _ ↦ map_add _ _ _)]

/-- Evaluating the `j`-th elementary symmetric polynomial `MvPolynomial.esymm ι R j` at a Boolean
point `x : ι → Bool` yields `((BooleanCircuit.hammingWeight x).choose j : R)`. -/
@[simp, grind =]
theorem evalCube_esymm (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι]
    (j : ℕ) (x : ι → Bool) :
    evalCube (MvPolynomial.esymm ι R j) x =
      ((BooleanCircuit.hammingWeight x).choose j : R) := by
  classical
  rw [MvPolynomial.esymm_eq_sum_monomial, evalCube_finset_sum]
  let ones : Finset ι := Finset.univ.filter (fun i ↦ x i = true)
  have hterm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard j,
      evalCube (MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) (1 : R)) x =
        if S ⊆ ones then 1 else 0 := by
    intro S _
    rw [evalCube_monomial, ← setMonomial_def, support_setMonomial]
    have hiff : (∀ i ∈ S, x i = true) ↔ S ⊆ ones :=
      ⟨fun h i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i hi⟩,
        fun h i hi ↦ (Finset.mem_filter.mp (h hi)).2⟩
    congr 1
    exact propext hiff
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset ι).powersetCard j).filter (fun S ↦ S ⊆ ones) =
      ones.powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hfilt, Finset.sum_const, Finset.card_powersetCard, ← BooleanCircuit.hammingWeight_def,
    nsmul_one]

/-- The total degree of `MvPolynomial.esymm ι R j` is at most `j`. -/
lemma totalDegree_esymm_le (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] (j : ℕ) :
    (MvPolynomial.esymm ι R j).totalDegree ≤ j := by
  classical
  rw [MvPolynomial.esymm_eq_sum_monomial]
  refine MvPolynomial.totalDegree_finsetSum_le fun S hS ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le _ (1 : R)).trans ?_
  rw [← setMonomial_def, sum_setMonomial, (Finset.mem_powersetCard.mp hS).2]

/-- Sparse multilinear table of the `j`-th elementary symmetric polynomial over `ι`. -/
noncomputable def sparseEsymm (R : Type*) [CommSemiring R] (ι : Type*) [Fintype ι]
    (j : ℕ) : Finset ι →₀ R :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard j, Finsupp.single S 1

/-- `sparseToMvPoly (sparseEsymm R ι j)` equals `MvPolynomial.esymm ι R j`. -/
lemma sparseToMvPoly_sparseEsymm (R : Type*) [CommSemiring R] (ι : Type*)
    [Fintype ι] (j : ℕ) :
    sparseToMvPoly (sparseEsymm R ι j) = MvPolynomial.esymm ι R j := by
  classical
  rw [sparseEsymm, sparseToMvPoly_finset_sum, MvPolynomial.esymm_eq_sum_monomial]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [sparseToMvPoly_def]
  by_cases h1 : (1 : R) = 0
  · simp [h1]
  · rw [Finsupp.sum, Finsupp.support_single S h1, Finset.sum_singleton,
      Finsupp.single_eq_same, setMonomial_def]

/-- Effective nonnegative starting weight `max (k + 1) 0` for interpolating on `[k + 1, k + r]`. -/
def weightIntervalStart (k : ℤ) : ℕ := (max (k + 1) 0).toNat

/-- Coefficient vector `(binomShiftMatrix R (weightIntervalStart k) r)⁻¹ *ᵥ c_shift` expressing a
consecutive Hamming-weight function in the elementary symmetric polynomial basis. -/
noncomputable def weightIntervalCoeffs {R : Type*} [CommRing R]
    (k : ℤ) (r : ℕ) (c : ℤ → R) : Fin r → R :=
  (binomShiftMatrix R (weightIntervalStart k) r)⁻¹.mulVec
    (fun i : Fin r ↦ c ((weightIntervalStart k + i.val : ℕ) : ℤ))

/-- Symmetric polynomial over `R` of degree at most `r - 1` taking prescribed values `c (|x|)` on
all Boolean vectors `x : ι → Bool` with `k + 1 ≤ |x| ≤ k + r`. -/
noncomputable def weightIntervalPoly (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) : MvPolynomial ι R :=
  ∑ j : Fin r, MvPolynomial.C (weightIntervalCoeffs k r c j) * MvPolynomial.esymm ι R j.val

/-- Definitional unfolding of `Computability.weightIntervalPoly`. -/
lemma weightIntervalPoly_def (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) :
    weightIntervalPoly R ι k r c =
      ∑ j : Fin r,
        MvPolynomial.C (weightIntervalCoeffs k r c j) * MvPolynomial.esymm ι R j.val := by rfl

/-- Total degree of `weightIntervalPoly R ι k r c` is at most `r - 1` (and `0` when `r ≤ 1`). -/
theorem totalDegree_weightIntervalPoly_le (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) :
    (weightIntervalPoly R ι k r c).totalDegree ≤ r - 1 := by
  rw [weightIntervalPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_esymm_le R j.val).trans (by omega)

/-- Exact evaluation of `weightIntervalPoly` on consecutive Hamming-weight slices: for every
`x : ι → Bool` with `k + 1 ≤ (hammingWeight x : ℤ) ≤ k + r`, `evalCube` equals `c |x|`. -/
theorem evalCube_weightIntervalPoly (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) {x : ι → Bool}
    (hlo : k + 1 ≤ (BooleanCircuit.hammingWeight x : ℤ))
    (hhi : (BooleanCircuit.hammingWeight x : ℤ) ≤ k + r) :
    evalCube (weightIntervalPoly R ι k r c) x = c (BooleanCircuit.hammingWeight x : ℤ) := by
  let m := weightIntervalStart k
  let w := BooleanCircuit.hammingWeight x
  have hm_eq : (m : ℤ) = max (k + 1) 0 := Int.toNat_of_nonneg (le_max_right _ _)
  have hmw : m ≤ w := by
    have h1 : (m : ℤ) ≤ (w : ℤ) := by rw [hm_eq]; exact max_le hlo (Nat.cast_nonneg w)
    exact_mod_cast h1
  have hlt_r : w - m < r := by
    have h1 : (w : ℤ) < (m : ℤ) + r := by
      rw [hm_eq]
      have hk : k + 1 ≤ max (k + 1) 0 := le_max_left _ _
      linarith
    omega
  let idx : Fin r := ⟨w - m, hlt_r⟩
  have hw_idx : m + idx.val = w := Nat.add_sub_of_le hmw
  rw [weightIntervalPoly_def, evalCube_finset_sum]
  have hsum : (∑ j : Fin r,
      evalCube (MvPolynomial.C (weightIntervalCoeffs k r c j) * MvPolynomial.esymm ι R j.val) x) =
      (binomShiftMatrix R m r).mulVec (weightIntervalCoeffs k r c) idx := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [evalCube_mul, evalCube_C, evalCube_esymm, binomShiftMatrix_apply, hw_idx, mul_comm]
  rw [hsum]
  dsimp [weightIntervalCoeffs, m]
  rw [Matrix.mulVec_mulVec, mul_inv_binomShiftMatrix, Matrix.one_mulVec]
  congr 1
  exact_mod_cast hw_idx

/-- Sparse multilinear table for `weightIntervalPoly R ι k r c`. -/
noncomputable def sparseWeightInterval (R : Type*) [CommRing R] (ι : Type*)
    [Fintype ι] (k : ℤ) (r : ℕ) (c : ℤ → R) : Finset ι →₀ R :=
  ∑ j : Fin r, weightIntervalCoeffs k r c j • sparseEsymm R ι j.val

/-- `sparseToMvPoly (sparseWeightInterval R ι k r c)` equals `weightIntervalPoly R ι k r c`. -/
lemma sparseToMvPoly_sparseWeightInterval (R : Type*) [CommRing R] (ι : Type*)
    [Fintype ι] (k : ℤ) (r : ℕ) (c : ℤ → R) :
    sparseToMvPoly (sparseWeightInterval R ι k r c) = weightIntervalPoly R ι k r c := by
  rw [sparseWeightInterval, sparseToMvPoly_finset_sum, weightIntervalPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : ∀ (a : R) (s : Finset ι →₀ R),
      sparseToMvPoly (a • s) = MvPolynomial.C a * sparseToMvPoly s := by
    intro a s
    rw [sparseToMvPoly_def, sparseToMvPoly_def,
      Finsupp.sum_smul_index' (fun S ↦ map_zero (MvPolynomial.monomial (setMonomial S)))]
    conv_lhs => rw [Finsupp.sum]
    conv_rhs => rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_eq_mul, ← MvPolynomial.C_mul_monomial]
  rw [hsmul, sparseToMvPoly_sparseEsymm]

/-- Support cardinality bound for `sparseWeightInterval R ι k r c`. -/
lemma card_mem_support_sparseWeightInterval_le {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] (k : ℤ) (r : ℕ) (c : ℤ → R) :
    ∀ S ∈ (sparseWeightInterval R ι k r c).support, S.card ≤ r - 1 := by
  classical
  intro S hS
  rw [sparseWeightInterval, Finsupp.mem_support_iff, finsupp_sum_apply_aux] at hS
  have hex : ∃ j : Fin r, (weightIntervalCoeffs k r c j • sparseEsymm R ι j.val) S ≠ 0 := by
    by_contra hno; push Not at hno
    exact hS (Finset.sum_eq_zero fun j _ ↦ hno j)
  rcases hex with ⟨j, hj⟩
  rw [Finsupp.smul_apply, smul_eq_mul] at hj
  have hj_esymm : sparseEsymm R ι j.val S ≠ 0 := right_ne_zero_of_mul hj
  rw [sparseEsymm, finsupp_sum_apply_aux] at hj_esymm
  have hexT : ∃ T ∈ (Finset.univ : Finset ι).powersetCard j.val,
      (Finsupp.single T (1 : R)) S ≠ 0 := by
    by_contra hno; push Not at hno
    exact hj_esymm (Finset.sum_eq_zero hno)
  rcases hexT with ⟨T, hT, hTS⟩
  rw [Finsupp.single_apply] at hTS
  split_ifs at hTS with heq
  · rw [← heq, (Finset.mem_powersetCard.mp hT).2]; omega
  · exact absurd rfl hTS

/-- Real-threshold Boolean predicate `[|x| / n ≥ θ]` (`true` for empty `ι` iff `θ ≤ 0`). -/
noncomputable def realThresholdBool {ι : Type*} [Fintype ι] (θ : ℝ) (x : ι → Bool) : Bool :=
  decide (θ * (Fintype.card ι : ℝ) ≤ (BooleanCircuit.hammingWeight x : ℝ))

/-- `realThresholdBool θ x = true` iff `θ * |ι| ≤ hammingWeight x`. -/
@[simp, grind =]
lemma realThresholdBool_eq_true_iff {ι : Type*} [Fintype ι] (θ : ℝ) (x : ι → Bool) :
    realThresholdBool θ x = true ↔
      θ * (Fintype.card ι : ℝ) ≤ (BooleanCircuit.hammingWeight x : ℝ) := by
  unfold realThresholdBool
  simp

/-- `realThresholdBool θ x = false` iff `hammingWeight x < θ * |ι|`. -/
@[simp, grind =]
lemma realThresholdBool_eq_false_iff {ι : Type*} [Fintype ι] (θ : ℝ) (x : ι → Bool) :
    realThresholdBool θ x = false ↔
      (BooleanCircuit.hammingWeight x : ℝ) < θ * (Fintype.card ι : ℝ) := by
  unfold realThresholdBool
  simp

/-- Local integer polynomial `A_{n, θ, B}` of degree at most `2 * B` that agrees with
`realThresholdBool θ` on every `x : Fin n → Bool` with `|(|x| : ℝ) - θ * n| ≤ B`. -/
noncomputable def localThresholdPoly (n : ℕ) (θ : ℝ) (B : ℕ) : MvPolynomial (Fin n) ℤ :=
  weightIntervalPoly ℤ (Fin n) (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1) (2 * B + 1)
    (fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0)

/-- `localThresholdPoly n θ B` has total degree at most `2 * B`. -/
lemma totalDegree_localThresholdPoly_le (n : ℕ) (θ : ℝ) (B : ℕ) :
    (localThresholdPoly n θ B).totalDegree ≤ 2 * B :=
  (totalDegree_weightIntervalPoly_le ℤ (Fin n) _ (2 * B + 1) _).trans (by omega)

/-- Whenever `|(|x| : ℝ) - θ * n| ≤ B`, `localThresholdPoly n θ B` evaluates on `{0, 1}^n` to the
exact threshold bit `boolBit ℤ (realThresholdBool θ x)`. -/
theorem evalCube_localThresholdPoly {n : ℕ} (θ : ℝ) (B : ℕ) {x : Fin n → Bool}
    (hclose : |(BooleanCircuit.hammingWeight x : ℝ) - θ * (n : ℝ)| ≤ (B : ℝ)) :
    evalCube (localThresholdPoly n θ B) x = boolBit ℤ (realThresholdBool θ x) := by
  rcases abs_le.mp hclose with ⟨hlo_r, hhi_r⟩
  let fz : ℤ := ⌊θ * (n : ℝ)⌋
  have hfz_le : (fz : ℝ) ≤ θ * (n : ℝ) := Int.floor_le (θ * (n : ℝ))
  have hlt_fz : θ * (n : ℝ) < (fz : ℝ) + 1 := Int.lt_floor_add_one (θ * (n : ℝ))
  have hlo : (fz - (B : ℤ) - 1) + 1 ≤ (BooleanCircuit.hammingWeight x : ℤ) := by
    have hlt_real : ((fz - (B : ℤ) - 1 : ℤ) : ℝ) < (BooleanCircuit.hammingWeight x : ℝ) := by
      push_cast; linarith
    have hlt_int : fz - (B : ℤ) - 1 < (BooleanCircuit.hammingWeight x : ℤ) := by
      exact_mod_cast hlt_real
    omega
  have hhi : (BooleanCircuit.hammingWeight x : ℤ) ≤ (fz - (B : ℤ) - 1) + (2 * B + 1 : ℕ) := by
    have hlt_real : (BooleanCircuit.hammingWeight x : ℝ) < ((fz + (B : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hlt_int : (BooleanCircuit.hammingWeight x : ℤ) < fz + (B : ℤ) + 1 := by
      exact_mod_cast hlt_real
    push_cast; omega
  rw [localThresholdPoly, evalCube_weightIntervalPoly ℤ _ _ _ hlo hhi]
  unfold realThresholdBool
  simp only [Fintype.card_fin, Int.cast_natCast, boolBit_def]
  classical
  by_cases hθ : θ * (n : ℝ) ≤ (BooleanCircuit.hammingWeight x : ℝ) <;> simp [hθ]

/-- Definitional unfolding of `localThresholdPoly`. -/
lemma localThresholdPoly_def (n : ℕ) (θ : ℝ) (B : ℕ) :
    localThresholdPoly n θ B =
      weightIntervalPoly ℤ (Fin n) (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1) (2 * B + 1)
        (fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0) := by
  rfl

/-- Sparse multilinear table for `localThresholdPoly n θ B`. -/
noncomputable def sparseLocalThreshold (n : ℕ) (θ : ℝ) (B : ℕ) : Finset (Fin n) →₀ ℤ :=
  sparseWeightInterval ℤ (Fin n) (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1) (2 * B + 1)
    (fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0)

/-- `sparseToMvPoly (sparseLocalThreshold n θ B)` equals `localThresholdPoly n θ B`. -/
lemma sparseToMvPoly_sparseLocalThreshold (n : ℕ) (θ : ℝ) (B : ℕ) :
    sparseToMvPoly (sparseLocalThreshold n θ B) = localThresholdPoly n θ B :=
  sparseToMvPoly_sparseWeightInterval ℤ (Fin n) _ _ _

/-- Every subset in `(sparseLocalThreshold n θ B).support` has cardinality at most `2 * B`. -/
lemma card_mem_support_sparseLocalThreshold_le (n : ℕ) (θ : ℝ) (B : ℕ) :
    ∀ S ∈ (sparseLocalThreshold n θ B).support, S.card ≤ 2 * B := fun S hS ↦
  (card_mem_support_sparseWeightInterval_le _ (2 * B + 1) _ S hS).trans (by omega)

end ElementarySymmetricAndWeightInterpolation

end Computability
