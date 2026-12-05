module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Matrix-Valued Polynomials, Bimodule Moment Pairings, and Gauss–Borel Factorization

Algebraic and analytic foundations of matrix-valued orthogonal and biorthogonal polynomials over an
arbitrary commutative ring `R`, with analytic Taylor specializations over normed fields and `ℂ`:
central scalar evaluation (`PaperLib.Matrix.evalPoly`, `PaperLib.Matrix.evalPolyRingHom`),
entrywise isomorphism (`PaperLib.Matrix.entryPoly`, `PaperLib.Matrix.ofEntryPoly`,
`PaperLib.Matrix.polyRingEquiv`), bimodule moment pairings (`PaperLib.Matrix.momentPairing`),
block Hankel regularity (`PaperLib.Matrix.blockHankelMatrix`,
`PaperLib.Matrix.IsRegularMomentSeq`), monic left/right orthogonal and biorthogonal sequences with
Schur-complement existence and uniqueness (`PaperLib.Matrix.leftMonicOrthogonalPoly`,
`PaperLib.Matrix.rightMonicOrthogonalPoly`, `PaperLib.Matrix.normingInvMatrix`,
`PaperLib.Matrix.normingMatrix`), Gauss–Borel block LDU factorization
(`PaperLib.Matrix.blockHankelMatrix_eq_gaussBorel`), and `2 × 2` benchmarks over `ℚ`.

## Main definitions

* `PaperLib.Matrix.evalPoly`, `PaperLib.Matrix.evalPolyRingHom`, `PaperLib.Matrix.entryPoly`,
  `PaperLib.Matrix.ofEntryPoly`, `PaperLib.Matrix.polyRingEquiv`.
* `PaperLib.Matrix.momentPairing`, `PaperLib.Matrix.blockHankelMatrix`,
  `PaperLib.Matrix.IsRegularMomentSeq`, `PaperLib.Matrix.IsMonicMatrixPolyDeg`,
  `PaperLib.Matrix.IsLeftMonicOrthogonal`, `PaperLib.Matrix.IsRightMonicOrthogonal`,
  `PaperLib.Matrix.IsBiorthogonalMatrixPolySeq`.
* `PaperLib.Matrix.leftMonicOrthogonalPoly`, `PaperLib.Matrix.rightMonicOrthogonalPoly`,
  `PaperLib.Matrix.normingInvMatrix`, `PaperLib.Matrix.normingMatrix`,
  `PaperLib.Matrix.diagBlockMatrix`, `PaperLib.Matrix.leftTaylorBlockMatrix`,
  `PaperLib.Matrix.rightTaylorBlockMatrix`, `PaperLib.Matrix.chebyshevMatrixMoment`.

## Main results

* `PaperLib.Matrix.iteratedDeriv_evalPoly_zero_div_factorial`,
  `PaperLib.Matrix.iteratedDeriv_evalPoly_mul_zero_div_factorial`: analytic Taylor coefficient
  identities.
* `PaperLib.Matrix.momentPairing_X_mul_eq`, `PaperLib.Matrix.momentPairing_X_pow_mul_eq`: shift
  symmetries of the bimodule moment pairing.
* `PaperLib.Matrix.isBiorthogonalMatrixPolySeq_of_isRegularMomentSeq`,
  `PaperLib.Matrix.det_blockHankelMatrix_succ`: constructive Schur-complement existence and
  determinant recursion.
* `PaperLib.Matrix.blockHankelMatrix_eq_gaussBorel`,
  `PaperLib.Matrix.isRegularMomentSeq_iff_exists_biorthogonal`: Gauss–Borel block LDU
  factorization and equivalence with regularity.
* `PaperLib.Matrix.not_isRegularMomentSeq_const_one_fin_two_rat`,
  `PaperLib.Matrix.isRegularMomentSeq_chebyshevMatrixMoment`: `2 × 2` singular and regular
  benchmarks over `ℚ`.

## References

* J. S. Geronimo, *Scattering theory and matrix orthogonal polynomials on the real line*,
  Circuits, Systems, and Signal Processing **1** (1982), no. 3–4, 471–495,
  doi:10.1007/bf01599024.
* A. J. Durán and W. Van Assche, *Orthogonal matrix polynomials and higher-order recurrence
  relations*, Linear Algebra and its Applications **219** (1995), 261–280,
  doi:10.1016/0024-3795(93)00218-o.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325982.
* G. Ariznabarreta, J. C. García-Ardila, M. Mañas, and F. Marcellán, *Non-Abelian integrable
  hierarchies: matrix biorthogonal polynomials and perturbations*, Journal of Physics A:
  Mathematical and Theoretical **51** (2018), no. 20, 205204, doi:10.1088/1751-8121/aab9ca.
-/

public section

open Finset Matrix
open scoped Polynomial

namespace PaperLib.Matrix

/-! ### 1. Matrix polynomial evaluation, entrywise isomorphism, and Taylor bridge -/

section EvalAndIso
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Scalar evaluation of `P ∈ (Matrix ι ι R)[X]` at `Matrix.scalar ι z`. -/
noncomputable def evalPoly (P : (Matrix ι ι R)[X]) (z : R) : Matrix ι ι R :=
  P.eval₂ (RingHom.id (Matrix ι ι R)) (Matrix.scalar ι z)

theorem evalPoly_def (P : (Matrix ι ι R)[X]) (z : R) :
    evalPoly P z = P.eval₂ (RingHom.id (Matrix ι ι R)) (Matrix.scalar ι z) := by rfl

/-- Scalar evaluation of matrix polynomials at `z : R` bundled as a ring homomorphism. -/
noncomputable def evalPolyRingHom (z : R) : (Matrix ι ι R)[X] →+* Matrix ι ι R :=
  Polynomial.eval₂RingHom' (RingHom.id (Matrix ι ι R)) (Matrix.scalar ι z) fun A ↦
    (Matrix.scalar_commute z (Commute.all z) A).symm

@[simp, grind =] theorem evalPolyRingHom_apply (z : R) (P : (Matrix ι ι R)[X]) :
    evalPolyRingHom z P = evalPoly P z := by rfl

@[simp, grind =] theorem evalPoly_zero (z : R) : evalPoly (0 : (Matrix ι ι R)[X]) z = 0 :=
  (evalPolyRingHom z).map_zero

@[simp, grind =] theorem evalPoly_one (z : R) : evalPoly (1 : (Matrix ι ι R)[X]) z = 1 :=
  (evalPolyRingHom z).map_one

@[simp, grind =] theorem evalPoly_add (P Q : (Matrix ι ι R)[X]) (z : R) :
    evalPoly (P + Q) z = evalPoly P z + evalPoly Q z := (evalPolyRingHom z).map_add P Q

@[simp, grind =] theorem evalPoly_sub (P Q : (Matrix ι ι R)[X]) (z : R) :
    evalPoly (P - Q) z = evalPoly P z - evalPoly Q z := (evalPolyRingHom z).map_sub P Q

@[simp, grind =] theorem evalPoly_neg (P : (Matrix ι ι R)[X]) (z : R) :
    evalPoly (-P) z = -evalPoly P z := (evalPolyRingHom z).map_neg P

@[simp, grind =] theorem evalPoly_mul (P Q : (Matrix ι ι R)[X]) (z : R) :
    evalPoly (P * Q) z = evalPoly P z * evalPoly Q z := (evalPolyRingHom z).map_mul P Q

@[simp, grind =] theorem evalPoly_pow (P : (Matrix ι ι R)[X]) (k : ℕ) (z : R) :
    evalPoly (P ^ k) z = evalPoly P z ^ k := (evalPolyRingHom z).map_pow P k

@[simp, grind =] theorem evalPoly_C (A : Matrix ι ι R) (z : R) :
    evalPoly (Polynomial.C A) z = A := by simp [evalPoly_def]

@[simp, grind =] theorem evalPoly_X (z : R) :
    evalPoly (Polynomial.X : (Matrix ι ι R)[X]) z = Matrix.scalar ι z := by simp [evalPoly_def]

@[grind =] theorem evalPoly_X_pow (k : ℕ) (z : R) :
    evalPoly ((Polynomial.X : (Matrix ι ι R)[X]) ^ k) z = Matrix.scalar ι (z ^ k) := by
  rw [evalPoly_pow, evalPoly_X, ← map_pow]

@[simp, grind =] theorem evalPoly_monomial (k : ℕ) (A : Matrix ι ι R) (z : R) :
    evalPoly (Polynomial.monomial k A) z = z ^ k • A := by
  rw [evalPoly_def, Polynomial.eval₂_monomial, RingHom.id_apply, ← map_pow]
  ext i j; simp [Matrix.scalar_apply, mul_comm]

@[grind =] theorem evalPoly_C_mul (A : Matrix ι ι R) (P : (Matrix ι ι R)[X]) (z : R) :
    evalPoly (Polynomial.C A * P) z = A * evalPoly P z := by rw [evalPoly_mul, evalPoly_C]

@[grind =] theorem evalPoly_mul_C (P : (Matrix ι ι R)[X]) (A : Matrix ι ι R) (z : R) :
    evalPoly (P * Polynomial.C A) z = evalPoly P z * A := by rw [evalPoly_mul, evalPoly_C]

@[grind =] theorem evalPoly_X_mul (P : (Matrix ι ι R)[X]) (z : R) :
    evalPoly (Polynomial.X * P) z = z • evalPoly P z := by
  rw [evalPoly_mul, evalPoly_X]; ext i j; simp [Matrix.scalar_apply]

@[grind =] theorem evalPoly_mul_X (P : (Matrix ι ι R)[X]) (z : R) :
    evalPoly (P * Polynomial.X) z = z • evalPoly P z := by rw [← Polynomial.X_mul, evalPoly_X_mul]

@[simp, grind =] theorem evalPoly_sum {α : Type*} (s : Finset α)
    (f : α → (Matrix ι ι R)[X]) (z : R) :
    evalPoly (∑ a ∈ s, f a) z = ∑ a ∈ s, evalPoly (f a) z := map_sum (evalPolyRingHom z) f s

/-- The `(i, j)` scalar polynomial extracted from `P ∈ (Matrix ι ι R)[X]`. -/
noncomputable def entryPoly (P : (Matrix ι ι R)[X]) (i j : ι) : R[X] :=
  ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k i j)

theorem entryPoly_def (P : (Matrix ι ι R)[X]) (i j : ι) :
    entryPoly P i j = ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k i j) := by rfl

@[simp, grind =] theorem coeff_entryPoly (P : (Matrix ι ι R)[X]) (i j : ι) (k : ℕ) :
    (entryPoly P i j).coeff k = P.coeff k i j := by
  rw [entryPoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (fun h ↦ absurd hk h)]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk (h ▸ hm)],
      Polynomial.notMem_support_iff.mp hk, Matrix.zero_apply]

/-- Assembles a matrix of scalar polynomials `M ∈ Matrix ι ι R[X]` into `(Matrix ι ι R)[X]`. -/
noncomputable def ofEntryPoly (M : Matrix ι ι R[X]) : (Matrix ι ι R)[X] :=
  ∑ k ∈ Finset.univ.biUnion (fun p : ι × ι ↦ (M p.1 p.2).support),
    Polynomial.monomial k (Matrix.of fun i j ↦ (M i j).coeff k)

theorem ofEntryPoly_def (M : Matrix ι ι R[X]) :
    ofEntryPoly M = ∑ k ∈ Finset.univ.biUnion (fun p : ι × ι ↦ (M p.1 p.2).support),
      Polynomial.monomial k (Matrix.of fun i j ↦ (M i j).coeff k) := by rfl

@[simp, grind =] theorem coeff_ofEntryPoly (M : Matrix ι ι R[X]) (k : ℕ) (i j : ι) :
    (ofEntryPoly M).coeff k i j = (M i j).coeff k := by
  let S := Finset.univ.biUnion (fun p : ι × ι ↦ (M p.1 p.2).support)
  have hmat : (ofEntryPoly M).coeff k =
      if k ∈ S then Matrix.of (fun r s ↦ (M r s).coeff k) else 0 := by
    rw [ofEntryPoly_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
    split_ifs with hk
    · exact (Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (fun h ↦ absurd hk h)).trans
        (by simp)
    · exact Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk (h ▸ hm)]
  rw [hmat]; split_ifs with hk
  · rfl
  · rw [Matrix.zero_apply]
    exact (Polynomial.notMem_support_iff.mp fun hmem ↦
      hk (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hmem⟩)).symm

/-- Canonical ring isomorphism `(Matrix ι ι R)[X] ≃+* Matrix ι ι R[X]`. -/
noncomputable def polyRingEquiv : (Matrix ι ι R)[X] ≃+* Matrix ι ι R[X] where
  toFun P := Matrix.of fun i j ↦ entryPoly P i j
  invFun M := ofEntryPoly M
  left_inv P := by ext k i j; simp
  right_inv M := by ext i j k; simp
  map_add' P Q := by ext i j k; simp
  map_mul' P Q := by
    ext i j k
    rw [Matrix.of_apply, coeff_entryPoly, Polynomial.coeff_mul, Matrix.sum_apply, Matrix.mul_apply,
      Polynomial.finsetSum_coeff]
    simp_rw [Matrix.of_apply, Polynomial.coeff_mul, coeff_entryPoly, Matrix.mul_apply]
    exact Finset.sum_comm

@[simp, grind =] theorem polyRingEquiv_apply (P : (Matrix ι ι R)[X]) (i j : ι) :
    polyRingEquiv P i j = entryPoly P i j := by rfl

@[simp, grind =] theorem polyRingEquiv_symm_apply (M : Matrix ι ι R[X]) :
    polyRingEquiv.symm M = ofEntryPoly M := by rfl

@[simp, grind =] theorem evalPoly_apply (P : (Matrix ι ι R)[X]) (z : R) (i j : ι) :
    evalPoly P z i j = (entryPoly P i j).eval z := by
  rw [evalPoly_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Matrix.sum_apply, entryPoly_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RingHom.id_apply, ← map_pow, Polynomial.eval_monomial]; simp [Matrix.scalar_apply]

@[simp] theorem entryPoly_derivative (P : (Matrix ι ι R)[X]) (i j : ι) :
    entryPoly (Polynomial.derivative P) i j = Polynomial.derivative (entryPoly P i j) := by
  ext k
  rw [coeff_entryPoly, Polynomial.coeff_derivative, Polynomial.coeff_derivative, coeff_entryPoly]
  have hnat : ∀ m : ℕ, (m : Matrix ι ι R) = Matrix.diagonal (fun _ : ι ↦ (m : R)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih, ← Matrix.diagonal_one, Matrix.diagonal_add]
  have hcast : P.coeff (k + 1) * ((k : Matrix ι ι R) + 1) =
      P.coeff (k + 1) * Matrix.diagonal (fun _ : ι ↦ (k : R) + 1) := by
    congr 1; simpa [Nat.cast_add, Nat.cast_one] using hnat (k + 1)
  rw [hcast, Matrix.mul_diagonal]
end EvalAndIso

section AnalyticEval
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise analytic derivative of `w ↦ evalPoly P w` over a nontrivially normed field. -/
theorem hasDerivAt_evalPoly_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P : (Matrix ι ι 𝕜)[X]) (z : 𝕜) (i j : ι) :
    HasDerivAt (fun w ↦ evalPoly P w i j) (evalPoly (Polynomial.derivative P) z i j) z := by
  simp_rw [evalPoly_apply, entryPoly_derivative]; exact (entryPoly P i j).hasDerivAt z

/-- Entrywise `deriv` of `w ↦ evalPoly P w` over a nontrivially normed field. -/
theorem deriv_evalPoly_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P : (Matrix ι ι 𝕜)[X]) (z : 𝕜) (i j : ι) :
    deriv (fun w ↦ evalPoly P w i j) z = evalPoly (Polynomial.derivative P) z i j :=
  (hasDerivAt_evalPoly_apply P z i j).deriv

/-- Entrywise Taylor coefficient identity `(k!)⁻¹ · (d^k / dw^k)|_{w=0} (P(w) i j) = P_k i j`. -/
theorem iteratedDeriv_evalPoly_zero_div_factorial (P : (Matrix ι ι ℂ)[X]) (k : ℕ) (i j : ι) :
    (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun w : ℂ ↦ evalPoly P w i j) 0 = P.coeff k i j := by
  induction k generalizing P with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, evalPoly_apply,
      ← Polynomial.coeff_zero_eq_eval_zero, coeff_entryPoly]
  | succ k ih =>
    have hstep : iteratedDeriv (k + 1) (fun w : ℂ ↦ evalPoly P w i j) 0 =
        iteratedDeriv k (fun w : ℂ ↦ evalPoly (Polynomial.derivative P) w i j) 0 := by
      rw [iteratedDeriv_succ', show (deriv fun w : ℂ ↦ evalPoly P w i j) =
        fun w : ℂ ↦ evalPoly (Polynomial.derivative P) w i j from
          funext fun w ↦ deriv_evalPoly_apply P w i j]
    have hfac : (((k + 1).factorial : ℂ))⁻¹ = ((k : ℂ) + 1)⁻¹ * (k.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv]
    have hcoeff : (Polynomial.derivative P).coeff k i j = ((k : ℂ) + 1) * P.coeff (k + 1) i j := by
      rw [← coeff_entryPoly, entryPoly_derivative, Polynomial.coeff_derivative, coeff_entryPoly]
      ring
    have hk_ne : ((k : ℂ) + 1) ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hstep, hfac, mul_assoc, ih (Polynomial.derivative P), hcoeff, ← mul_assoc,
      inv_mul_cancel₀ hk_ne, one_mul]

/-- Entrywise `k`-th Taylor coefficient at `0` of `P(w) · A · Q(w)` over `ℂ`. -/
theorem iteratedDeriv_evalPoly_mul_zero_div_factorial (P Q : (Matrix ι ι ℂ)[X])
    (A : Matrix ι ι ℂ) (k : ℕ) (i j : ι) :
    (k.factorial : ℂ)⁻¹ *
        iteratedDeriv k (fun w : ℂ ↦ (evalPoly P w * A * evalPoly Q w) i j) 0 =
      (∑ l ∈ Finset.range (k + 1), P.coeff l * A * Q.coeff (k - l)) i j := by
  have hfun : (fun w : ℂ ↦ (evalPoly P w * A * evalPoly Q w) i j) =
      fun w : ℂ ↦ evalPoly (P * Polynomial.C A * Q) w i j := by
    ext w; rw [evalPoly_mul, evalPoly_mul, evalPoly_C]
  have hmat : (P * Polynomial.C A * Q).coeff k =
      ∑ l ∈ Finset.range (k + 1), P.coeff l * A * Q.coeff (k - l) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l r ↦ (P * Polynomial.C A).coeff l * Q.coeff r)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Polynomial.coeff_mul_C]
  rw [hfun, iteratedDeriv_evalPoly_zero_div_factorial, hmat]
end AnalyticEval

/-! ### 2. Matrix bimodule moment pairing -/

section MomentPairing
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The `Matrix ι ι R`-bimodule moment pairing `⟨P, Q⟩_μ = ∑_{i, j} P_i μ_{i+j} Q_j`. -/
noncomputable def momentPairing (μ : ℕ → Matrix ι ι R)
    (P Q : (Matrix ι ι R)[X]) : Matrix ι ι R :=
  ∑ i ∈ P.support, ∑ j ∈ Q.support, P.coeff i * μ (i + j) * Q.coeff j

theorem momentPairing_def (μ : ℕ → Matrix ι ι R) (P Q : (Matrix ι ι R)[X]) :
    momentPairing μ P Q = ∑ i ∈ P.support, ∑ j ∈ Q.support, P.coeff i * μ (i + j) * Q.coeff j := by
      rfl

private lemma momentPairing_eq_poly_sum (μ : ℕ → Matrix ι ι R) (P Q : (Matrix ι ι R)[X]) :
    momentPairing μ P Q = P.sum fun i A ↦ Q.sum fun j B ↦ A * μ (i + j) * B := rfl

/-- Expresses `momentPairing μ P Q` over fixed degree-bounding ranges. -/
theorem momentPairing_eq_sum_range (μ : ℕ → Matrix ι ι R) (P Q : (Matrix ι ι R)[X])
    {m n : ℕ} (hP : ∀ i > m, P.coeff i = 0) (hQ : ∀ j > n, Q.coeff j = 0) :
    momentPairing μ P Q = ∑ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range (n + 1), P.coeff i * μ (i + j) * Q.coeff j := by
  have hsubP : P.support ⊆ Finset.range (m + 1) := fun i hi ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]; by_contra hlt
    exact Polynomial.mem_support_iff.mp hi (hP i (Nat.lt_of_not_ge hlt))
  have hsubQ : Q.support ⊆ Finset.range (n + 1) := fun j hj ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]; by_contra hlt
    exact Polynomial.mem_support_iff.mp hj (hQ j (Nat.lt_of_not_ge hlt))
  rw [momentPairing_def, Finset.sum_subset hsubP fun i _ hi ↦ by
    rw [Polynomial.notMem_support_iff.mp hi]; simp]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_subset hsubQ fun j _ hj ↦ by
    rw [Polynomial.notMem_support_iff.mp hj, mul_zero]

@[simp, grind =] theorem momentPairing_zero_left (μ : ℕ → Matrix ι ι R) (Q : (Matrix ι ι R)[X]) :
    momentPairing μ 0 Q = 0 := by simp [momentPairing_def]

@[simp, grind =] theorem momentPairing_zero_right (μ : ℕ → Matrix ι ι R) (P : (Matrix ι ι R)[X]) :
    momentPairing μ P 0 = 0 := by simp [momentPairing_def]

@[simp, grind =] theorem momentPairing_add_left (μ : ℕ → Matrix ι ι R)
    (P₁ P₂ Q : (Matrix ι ι R)[X]) :
    momentPairing μ (P₁ + P₂) Q = momentPairing μ P₁ Q + momentPairing μ P₂ Q := by
  simp_rw [momentPairing_eq_poly_sum]
  refine Polynomial.sum_add_index P₁ P₂ _ (fun _ ↦ by simp [Polynomial.sum_def]) fun _ _ _ ↦ by
    rw [← Polynomial.sum_add]; simp [add_mul]

@[simp, grind =] theorem momentPairing_add_right (μ : ℕ → Matrix ι ι R)
    (P Q₁ Q₂ : (Matrix ι ι R)[X]) :
    momentPairing μ P (Q₁ + Q₂) = momentPairing μ P Q₁ + momentPairing μ P Q₂ := by
  simp_rw [momentPairing_eq_poly_sum, ← Polynomial.sum_add]
  refine congr_arg (P.sum ·) (funext₂ fun _ _ ↦ ?_)
  exact Polynomial.sum_add_index Q₁ Q₂ _ (fun _ ↦ by simp) fun _ _ _ ↦ by simp [mul_add]

@[simp, grind =] theorem momentPairing_neg_left (μ : ℕ → Matrix ι ι R) (P Q : (Matrix ι ι R)[X]) :
    momentPairing μ (-P) Q = -momentPairing μ P Q := by
  rw [momentPairing_def, momentPairing_def, Polynomial.support_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_neg_distrib]; simp

@[simp, grind =] theorem momentPairing_neg_right (μ : ℕ → Matrix ι ι R) (P Q : (Matrix ι ι R)[X]) :
    momentPairing μ P (-Q) = -momentPairing μ P Q := by
  rw [momentPairing_def, momentPairing_def, Polynomial.support_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_neg_distrib]; simp

@[simp, grind =] theorem momentPairing_sub_left (μ : ℕ → Matrix ι ι R)
    (P₁ P₂ Q : (Matrix ι ι R)[X]) :
    momentPairing μ (P₁ - P₂) Q = momentPairing μ P₁ Q - momentPairing μ P₂ Q := by
  rw [sub_eq_add_neg, momentPairing_add_left, momentPairing_neg_left, ← sub_eq_add_neg]

@[simp, grind =] theorem momentPairing_sub_right (μ : ℕ → Matrix ι ι R)
    (P Q₁ Q₂ : (Matrix ι ι R)[X]) :
    momentPairing μ P (Q₁ - Q₂) = momentPairing μ P Q₁ - momentPairing μ P Q₂ := by
  rw [sub_eq_add_neg, momentPairing_add_right, momentPairing_neg_right, ← sub_eq_add_neg]

@[simp, grind =] theorem momentPairing_sum_left {α : Type*} (μ : ℕ → Matrix ι ι R) (s : Finset α)
    (f : α → (Matrix ι ι R)[X]) (Q : (Matrix ι ι R)[X]) :
    momentPairing μ (∑ a ∈ s, f a) Q = ∑ a ∈ s, momentPairing μ (f a) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem momentPairing_sum_right {α : Type*} (μ : ℕ → Matrix ι ι R)
    (P : (Matrix ι ι R)[X]) (s : Finset α) (g : α → (Matrix ι ι R)[X]) :
    momentPairing μ P (∑ a ∈ s, g a) = ∑ a ∈ s, momentPairing μ P (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem momentPairing_monomial (μ : ℕ → Matrix ι ι R) (i j : ℕ)
    (A B : Matrix ι ι R) :
    momentPairing μ (Polynomial.monomial i A) (Polynomial.monomial j B) = A * μ (i + j) * B := by
  rw [momentPairing_eq_poly_sum, Polynomial.sum_monomial_index A _ (by simp [Polynomial.sum_def])]
  exact Polynomial.sum_monomial_index B _ (by simp)

@[simp, grind =] theorem momentPairing_C_mul_left (μ : ℕ → Matrix ι ι R) (A : Matrix ι ι R)
    (P Q : (Matrix ι ι R)[X]) :
    momentPairing μ (Polynomial.C A * P) Q = A * momentPairing μ P Q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [mul_add, momentPairing_add_left, momentPairing_add_left, ih₁, ih₂, mul_add]
  | monomial i B =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ jh₁ jh₂ => rw [momentPairing_add_right, momentPairing_add_right, jh₁, jh₂, mul_add]
    | monomial j D =>
      rw [Polynomial.C_mul_monomial, momentPairing_monomial, momentPairing_monomial]
      simp only [Matrix.mul_assoc]

@[simp, grind =] theorem momentPairing_mul_C_right (μ : ℕ → Matrix ι ι R)
    (P Q : (Matrix ι ι R)[X]) (B : Matrix ι ι R) :
    momentPairing μ P (Q * Polynomial.C B) = momentPairing μ P Q * B := by
  induction Q using Polynomial.induction_on' with
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [add_mul, momentPairing_add_right, momentPairing_add_right, ih₁, ih₂, add_mul]
  | monomial j D =>
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ jh₁ jh₂ => rw [momentPairing_add_left, momentPairing_add_left, jh₁, jh₂, add_mul]
    | monomial i A =>
      rw [← Polynomial.monomial_zero_left (a := B), Polynomial.monomial_mul_monomial, add_zero,
        momentPairing_monomial, momentPairing_monomial]
      simp only [Matrix.mul_assoc]

@[simp, grind =] theorem momentPairing_X_pow_X_pow (μ : ℕ → Matrix ι ι R) (i j : ℕ) :
    momentPairing μ (Polynomial.X ^ i) (Polynomial.X ^ j) = μ (i + j) := by
  rw [Polynomial.X_pow_eq_monomial, Polynomial.X_pow_eq_monomial, momentPairing_monomial,
    one_mul, mul_one]

@[simp, grind =] theorem momentPairing_one_one (μ : ℕ → Matrix ι ι R) :
    momentPairing μ 1 1 = μ 0 := by simpa using momentPairing_X_pow_X_pow μ 0 0

@[simp, grind =] theorem momentPairing_C_left (μ : ℕ → Matrix ι ι R) (A : Matrix ι ι R)
    (Q : (Matrix ι ι R)[X]) :
    momentPairing μ (Polynomial.C A) Q = A * momentPairing μ 1 Q := by
  simpa using momentPairing_C_mul_left μ A 1 Q

@[simp, grind =] theorem momentPairing_C_right (μ : ℕ → Matrix ι ι R) (P : (Matrix ι ι R)[X])
    (B : Matrix ι ι R) :
    momentPairing μ P (Polynomial.C B) = momentPairing μ P 1 * B := by
  simpa using momentPairing_mul_C_right μ P 1 B

/-- Multiplication-by-`X` shift symmetry `⟨X · P, Q⟩_μ = ⟨P, Q · X⟩_μ`. -/
theorem momentPairing_X_mul_eq (μ : ℕ → Matrix ι ι R) (P Q : (Matrix ι ι R)[X]) :
    momentPairing μ (Polynomial.X * P) Q = momentPairing μ P (Q * Polynomial.X) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => rw [mul_add, momentPairing_add_left, ih₁, ih₂, ← momentPairing_add_left]
  | monomial i A =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ jh₁ jh₂ => rw [momentPairing_add_right, jh₁, jh₂, add_mul, momentPairing_add_right]
    | monomial j B =>
      rw [Polynomial.X_mul, Polynomial.monomial_mul_X, Polynomial.monomial_mul_X,
        momentPairing_monomial, momentPairing_monomial]; congr 3; omega

/-- Iterated shift symmetry `⟨X^k · P, Q⟩_μ = ⟨P, Q · X^k⟩_μ`. -/
theorem momentPairing_X_pow_mul_eq (μ : ℕ → Matrix ι ι R) (k : ℕ) (P Q : (Matrix ι ι R)[X]) :
    momentPairing μ (Polynomial.X ^ k * P) Q = momentPairing μ P (Q * Polynomial.X ^ k) := by
  induction k generalizing P Q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, momentPairing_X_mul_eq, ih P (Q * Polynomial.X), mul_assoc,
      ← pow_succ']
end MomentPairing

/-! ### 3. Block Hankel moment matrices and regularity -/

section BlockHankel
variable {ι R : Type*}

/-- The `n`-th block Hankel moment matrix `U_n = [μ_{j+k}]_{0 ≤ j, k ≤ n}`. -/
def blockHankelMatrix (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R :=
  Matrix.of fun p q ↦ μ ((p.1 : ℕ) + (q.1 : ℕ)) p.2 q.2

theorem blockHankelMatrix_def (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    blockHankelMatrix μ n = Matrix.of fun p q ↦ μ ((p.1 : ℕ) + (q.1 : ℕ)) p.2 q.2 := by rfl

@[simp, grind =] theorem blockHankelMatrix_apply (μ : ℕ → Matrix ι ι R) (n : ℕ)
    (p q : Fin (n + 1) × ι) :
    blockHankelMatrix μ n p q = μ ((p.1 : ℕ) + (q.1 : ℕ)) p.2 q.2 := by rfl

/-- Regularity of `μ : ℕ → Matrix ι ι R`: every `blockHankelMatrix μ n` has unit determinant. -/
def IsRegularMomentSeq [Fintype ι] [DecidableEq ι] [CommRing R] (μ : ℕ → Matrix ι ι R) : Prop :=
  ∀ n : ℕ, IsUnit (blockHankelMatrix μ n).det

theorem isRegularMomentSeq_def [Fintype ι] [DecidableEq ι] [CommRing R] (μ : ℕ → Matrix ι ι R) :
    IsRegularMomentSeq μ = ∀ n : ℕ, IsUnit (blockHankelMatrix μ n).det := by rfl

@[grind =] theorem isRegularMomentSeq_iff [Fintype ι] [DecidableEq ι] [CommRing R]
    {μ : ℕ → Matrix ι ι R} :
    IsRegularMomentSeq μ ↔ ∀ n : ℕ, IsUnit (blockHankelMatrix μ n).det := by exact Iff.rfl

/-- Over a field `K`, regularity of `μ` is equivalent to `∀ n, (blockHankelMatrix μ n).det ≠ 0`. -/
theorem isRegularMomentSeq_iff_det_ne_zero {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {μ : ℕ → Matrix ι ι K} :
    IsRegularMomentSeq μ ↔ ∀ n : ℕ, (blockHankelMatrix μ n).det ≠ 0 := by
  simp [isRegularMomentSeq_iff]
end BlockHankel

/-! ### 4. Monic matrix orthogonal and biorthogonal polynomial sequences -/

private def blockZeroEquiv (ι : Type*) : ι ≃ Fin 1 × ι where
  toFun r := (0, r); invFun p := p.2; left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private def blockSplitEquiv (n : ℕ) (ι : Type*) : (Fin (n + 1) × ι) ⊕ ι ≃ Fin (n + 2) × ι where
  toFun | Sum.inl (k, r) => (k.castSucc, r) | Sum.inr r => (Fin.last (n + 1), r)
  invFun p := if h : (p.1 : ℕ) < n + 1 then Sum.inl (⟨p.1, h⟩, p.2) else Sum.inr p.2
  left_inv | Sum.inl (k, _) => by simp [k.isLt] | Sum.inr _ => by simp
  right_inv := fun ⟨k, _⟩ ↦ by
    by_cases hk : (k : ℕ) < n + 1
    · simp [hk]
    · have hlast : k = Fin.last (n + 1) := Fin.ext (by have := k.isLt; simp [Fin.val_last]; omega)
      subst hlast; simp

private lemma blockHankelMatrix_transpose {ι R : Type*} (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    blockHankelMatrix (fun m ↦ (μ m)ᵀ) n = (blockHankelMatrix μ n)ᵀ := by
  ext ⟨j, r⟩ ⟨k, s⟩; simp [blockHankelMatrix, Nat.add_comm]

section Biorthogonal
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- `IsMonicMatrixPolyDeg P n` states that `P.coeff n = 1` and `P.coeff k = 0` for all `k > n`. -/
def IsMonicMatrixPolyDeg (P : (Matrix ι ι R)[X]) (n : ℕ) : Prop :=
  P.coeff n = 1 ∧ ∀ k > n, P.coeff k = 0

theorem isMonicMatrixPolyDeg_def (P : (Matrix ι ι R)[X]) (n : ℕ) :
    IsMonicMatrixPolyDeg P n = (P.coeff n = 1 ∧ ∀ k > n, P.coeff k = 0) := by rfl

@[grind =] theorem isMonicMatrixPolyDeg_iff {P : (Matrix ι ι R)[X]} {n : ℕ} :
    IsMonicMatrixPolyDeg P n ↔ P.coeff n = 1 ∧ ∀ k > n, P.coeff k = 0 := by exact Iff.rfl

/-- Over a nontrivial ring and nonempty index type, `IsMonicMatrixPolyDeg P n` is equivalent to
`P.Monic ∧ P.natDegree = n`. -/
theorem isMonicMatrixPolyDeg_iff_monic_and_natDegree [Nonempty ι] [Nontrivial R]
    {P : (Matrix ι ι R)[X]} {n : ℕ} :
    IsMonicMatrixPolyDeg P n ↔ P.Monic ∧ P.natDegree = n := by
  refine ⟨fun ⟨hn, hgt⟩ ↦ ?_, fun ⟨hmon, hdeg⟩ ↦ ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have hne : (1 : Matrix ι ι R) ≠ 0 :=
      fun h0 ↦ one_ne_zero (α := R) (by simpa using congr_fun (congr_fun h0 i) i)
    have hdeg : P.natDegree = n := le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
      (Polynomial.le_natDegree_of_ne_zero (hn.symm ▸ hne))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hn], hdeg⟩
  · subst hdeg; exact ⟨hmon.leadingCoeff, fun _ hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hk⟩

/-- Left monic matrix orthogonality of `(PL, Cinv)` with respect to `μ`. -/
def IsLeftMonicOrthogonal (μ : ℕ → Matrix ι ι R)
    (PL : ℕ → (Matrix ι ι R)[X]) (Cinv : ℕ → Matrix ι ι R) : Prop :=
  (∀ n : ℕ, IsMonicMatrixPolyDeg (PL n) n) ∧ (∀ n : ℕ, IsUnit (Cinv n)) ∧
    (∀ n k : ℕ, k < n → momentPairing μ (PL n) (Polynomial.X ^ k) = 0) ∧
    (∀ n : ℕ, momentPairing μ (PL n) (Polynomial.X ^ n) = Cinv n)

theorem isLeftMonicOrthogonal_def (μ : ℕ → Matrix ι ι R)
    (PL : ℕ → (Matrix ι ι R)[X]) (Cinv : ℕ → Matrix ι ι R) :
    IsLeftMonicOrthogonal μ PL Cinv = ((∀ n, IsMonicMatrixPolyDeg (PL n) n) ∧
      (∀ n, IsUnit (Cinv n)) ∧ (∀ n k, k < n → momentPairing μ (PL n) (Polynomial.X ^ k) = 0) ∧
      (∀ n, momentPairing μ (PL n) (Polynomial.X ^ n) = Cinv n)) := by rfl

@[grind =] theorem isLeftMonicOrthogonal_iff {μ : ℕ → Matrix ι ι R}
    {PL : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R} :
    IsLeftMonicOrthogonal μ PL Cinv ↔ (∀ n, IsMonicMatrixPolyDeg (PL n) n) ∧
      (∀ n, IsUnit (Cinv n)) ∧ (∀ n k, k < n → momentPairing μ (PL n) (Polynomial.X ^ k) = 0) ∧
      (∀ n, momentPairing μ (PL n) (Polynomial.X ^ n) = Cinv n) := by exact Iff.rfl

/-- Right monic matrix orthogonality of `(PR, Cinv)` with respect to `μ`. -/
def IsRightMonicOrthogonal (μ : ℕ → Matrix ι ι R)
    (PR : ℕ → (Matrix ι ι R)[X]) (Cinv : ℕ → Matrix ι ι R) : Prop :=
  (∀ n : ℕ, IsMonicMatrixPolyDeg (PR n) n) ∧ (∀ n : ℕ, IsUnit (Cinv n)) ∧
    (∀ n k : ℕ, k < n → momentPairing μ (Polynomial.X ^ k) (PR n) = 0) ∧
    (∀ n : ℕ, momentPairing μ (Polynomial.X ^ n) (PR n) = Cinv n)

theorem isRightMonicOrthogonal_def (μ : ℕ → Matrix ι ι R)
    (PR : ℕ → (Matrix ι ι R)[X]) (Cinv : ℕ → Matrix ι ι R) :
    IsRightMonicOrthogonal μ PR Cinv = ((∀ n, IsMonicMatrixPolyDeg (PR n) n) ∧
      (∀ n, IsUnit (Cinv n)) ∧ (∀ n k, k < n → momentPairing μ (Polynomial.X ^ k) (PR n) = 0) ∧
      (∀ n, momentPairing μ (Polynomial.X ^ n) (PR n) = Cinv n)) := by rfl

@[grind =] theorem isRightMonicOrthogonal_iff {μ : ℕ → Matrix ι ι R}
    {PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R} :
    IsRightMonicOrthogonal μ PR Cinv ↔ (∀ n, IsMonicMatrixPolyDeg (PR n) n) ∧
      (∀ n, IsUnit (Cinv n)) ∧ (∀ n k, k < n → momentPairing μ (Polynomial.X ^ k) (PR n) = 0) ∧
      (∀ n, momentPairing μ (Polynomial.X ^ n) (PR n) = Cinv n) := by exact Iff.rfl

/-- Biorthogonality of monic matrix polynomial sequences `(PL, PR)` with inverse norming matrices
`Cinv` (`⟨PL n, PR m⟩_μ = δ_{n,m} Cinv n`). -/
def IsBiorthogonalMatrixPolySeq (μ : ℕ → Matrix ι ι R)
    (PL PR : ℕ → (Matrix ι ι R)[X]) (Cinv : ℕ → Matrix ι ι R) : Prop :=
  (∀ n : ℕ, IsMonicMatrixPolyDeg (PL n) n) ∧ (∀ n : ℕ, IsMonicMatrixPolyDeg (PR n) n) ∧
    (∀ n : ℕ, IsUnit (Cinv n)) ∧
    (∀ n m : ℕ, momentPairing μ (PL n) (PR m) = if n = m then Cinv n else 0)

theorem isBiorthogonalMatrixPolySeq_def (μ : ℕ → Matrix ι ι R)
    (PL PR : ℕ → (Matrix ι ι R)[X]) (Cinv : ℕ → Matrix ι ι R) :
    IsBiorthogonalMatrixPolySeq μ PL PR Cinv = ((∀ n, IsMonicMatrixPolyDeg (PL n) n) ∧
      (∀ n, IsMonicMatrixPolyDeg (PR n) n) ∧ (∀ n, IsUnit (Cinv n)) ∧
      (∀ n m, momentPairing μ (PL n) (PR m) = if n = m then Cinv n else 0)) := by rfl

@[grind =] theorem isBiorthogonalMatrixPolySeq_iff {μ : ℕ → Matrix ι ι R}
    {PL PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R} :
    IsBiorthogonalMatrixPolySeq μ PL PR Cinv ↔ (∀ n, IsMonicMatrixPolyDeg (PL n) n) ∧
      (∀ n, IsMonicMatrixPolyDeg (PR n) n) ∧ (∀ n, IsUnit (Cinv n)) ∧
      (∀ n m, momentPairing μ (PL n) (PR m) = if n = m then Cinv n else 0) := by exact Iff.rfl

private noncomputable def transposePoly (P : (Matrix ι ι R)[X]) : (Matrix ι ι R)[X] :=
  ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k)ᵀ

private lemma coeff_transposePoly (P : (Matrix ι ι R)[X]) (k : ℕ) :
    (transposePoly P).coeff k = (P.coeff k)ᵀ := by
  rw [transposePoly, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk]) (fun h ↦ absurd hk h)]; simp
  · rw [Finset.sum_eq_zero fun m hm ↦ by simp [show m ≠ k from fun h ↦ hk (h ▸ hm)],
      Polynomial.notMem_support_iff.mp hk, Matrix.transpose_zero]

private lemma transposePoly_involutive (P : (Matrix ι ι R)[X]) :
    transposePoly (transposePoly P) = P := by ext k r s; simp [coeff_transposePoly]

private lemma isMonicMatrixPolyDeg_transposePoly {P : (Matrix ι ι R)[X]} {n : ℕ} :
    IsMonicMatrixPolyDeg (transposePoly P) n ↔ IsMonicMatrixPolyDeg P n := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, fun k hk ↦ ?_⟩⟩
  · rw [← Matrix.transpose_transpose (P.coeff n), ← coeff_transposePoly, h1, Matrix.transpose_one]
  · rw [← Matrix.transpose_transpose (P.coeff k), ← coeff_transposePoly, h2 k hk,
      Matrix.transpose_zero]
  · rw [coeff_transposePoly, h1, Matrix.transpose_one]
  · rw [coeff_transposePoly, h2 k hk, Matrix.transpose_zero]

private lemma momentPairing_transpose (μ : ℕ → Matrix ι ι R) (P Q : (Matrix ι ι R)[X]) :
    (momentPairing μ P Q)ᵀ =
      momentPairing (fun k ↦ (μ k)ᵀ) (transposePoly Q) (transposePoly P) := by
  have hadd : ∀ A B : (Matrix ι ι R)[X],
      transposePoly (A + B) = transposePoly A + transposePoly B :=
    fun A B ↦ by ext k r s; simp [coeff_transposePoly]
  have hmon : ∀ (i : ℕ) (A : Matrix ι ι R),
      transposePoly (Polynomial.monomial i A) = Polynomial.monomial i Aᵀ := fun i A ↦ by
    ext k r s
    rw [coeff_transposePoly, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs <;> simp
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => simp [hadd, ih₁, ih₂]
  | monomial i A =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ jh₁ jh₂ => simp [hadd, jh₁, jh₂]
    | monomial j B => simp [hmon, Matrix.mul_assoc, Nat.add_comm]

private lemma isRightMonicOrthogonal_iff_transpose {μ : ℕ → Matrix ι ι R}
    {PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R} :
    IsRightMonicOrthogonal μ PR Cinv ↔
      IsLeftMonicOrthogonal (fun k ↦ (μ k)ᵀ) (fun n ↦ transposePoly (PR n))
        (fun n ↦ (Cinv n)ᵀ) := by
  have hXk : ∀ k : ℕ, transposePoly (Polynomial.X ^ k : (Matrix ι ι R)[X]) = Polynomial.X ^ k :=
    fun k ↦ by
      ext m r s; rw [coeff_transposePoly, Polynomial.coeff_X_pow]
      split_ifs <;> simp [Matrix.one_apply, eq_comm]
  have hunit : ∀ M : Matrix ι ι R, IsUnit Mᵀ ↔ IsUnit M := fun M ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun n ↦ isMonicMatrixPolyDeg_transposePoly.mpr (h1 n),
    fun n ↦ (hunit _).mpr (h2 n), fun n k hkn ↦ ?_, fun n ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun n ↦ isMonicMatrixPolyDeg_transposePoly.mp (h1 n),
    fun n ↦ (hunit _).mp (h2 n), fun n k hkn ↦ ?_, fun n ↦ ?_⟩⟩
  · rw [← hXk k, ← momentPairing_transpose, h3 n k hkn, Matrix.transpose_zero]
  · rw [← hXk n, ← momentPairing_transpose, h4 n]
  · rw [← Matrix.transpose_transpose (momentPairing _ _ _), momentPairing_transpose, hXk k,
      h3 n k hkn, Matrix.transpose_zero]
  · rw [← Matrix.transpose_transpose (momentPairing _ _ _), momentPairing_transpose, hXk n,
      h4 n, Matrix.transpose_transpose]

private lemma isBiorthogonalMatrixPolySeq_transpose {μ : ℕ → Matrix ι ι R}
    {PL PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R}
    (h : IsBiorthogonalMatrixPolySeq μ PL PR Cinv) :
    IsBiorthogonalMatrixPolySeq (fun k ↦ (μ k)ᵀ) (fun n ↦ transposePoly (PR n))
      (fun n ↦ transposePoly (PL n)) (fun n ↦ (Cinv n)ᵀ) := by
  refine ⟨fun n ↦ isMonicMatrixPolyDeg_transposePoly.mpr (h.2.1 n),
    fun n ↦ isMonicMatrixPolyDeg_transposePoly.mpr (h.1 n),
    fun n ↦ (Cinv n)ᵀ.isUnit_iff_isUnit_det.mpr
      (by rw [Matrix.det_transpose]; exact (Cinv n).isUnit_iff_isUnit_det.mp (h.2.2.1 n)),
    fun n m ↦ ?_⟩
  rw [← momentPairing_transpose, h.2.2.2 m n]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Ne.symm hmn]

private lemma poly_eq_sum_range_mul_C {P : (Matrix ι ι R)[X]} {d : ℕ}
    (hP : ∀ k > d, P.coeff k = 0) :
    P = ∑ k ∈ Finset.range (d + 1), Polynomial.X ^ k * Polynomial.C (P.coeff k) := by
  ext m; rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul]
  by_cases hm : m ≤ d
  · rw [Finset.sum_eq_single m (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h)]; simp
  · rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [show m ≠ k from by have := Finset.mem_range.mp hk; omega], hP m (by omega)]

private lemma exists_left_span_of_monic_seq {Q : ℕ → (Matrix ι ι R)[X]}
    (hQ : ∀ n, IsMonicMatrixPolyDeg (Q n) n) :
    ∀ (d : ℕ) (F : (Matrix ι ι R)[X]), (∀ k > d, F.coeff k = 0) →
      ∃ c : ℕ → Matrix ι ι R, F = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Q j := by
  intro d; induction d with
  | zero =>
    intro F hF; refine ⟨fun _ ↦ F.coeff 0, ?_⟩; rw [Finset.sum_range_one]; ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [(hQ 0).1]
    · rw [hF k (Nat.pos_of_ne_zero hk), Polynomial.coeff_C_mul,
        (hQ 0).2 k (Nat.pos_of_ne_zero hk), mul_zero]
  | succ d ih =>
    intro F hF
    let R_rem := F - Polynomial.C (F.coeff (d + 1)) * Q (d + 1)
    have hrem : ∀ k > d, R_rem.coeff k = 0 := fun k hk ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk'
      · simp [R_rem, (hQ (d + 1)).1]
      · simp [R_rem, hF k hk', (hQ (d + 1)).2 k hk']
    obtain ⟨c, hc⟩ := ih R_rem hrem
    refine ⟨fun j ↦ if j = d + 1 then F.coeff (d + 1) else c j, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun j hj ↦ show Polynomial.C (if j = d + 1 then F.coeff (d + 1)
      else c j) * Q j = Polynomial.C (c j) * Q j by simp [Nat.ne_of_lt (Finset.mem_range.mp hj)],
      ← hc]; simp [R_rem]

private lemma exists_right_span_of_monic_seq {Q : ℕ → (Matrix ι ι R)[X]}
    (hQ : ∀ n, IsMonicMatrixPolyDeg (Q n) n) (d : ℕ) (F : (Matrix ι ι R)[X])
    (hF : ∀ k > d, F.coeff k = 0) :
    ∃ c : ℕ → Matrix ι ι R, F = ∑ j ∈ Finset.range (d + 1), Q j * Polynomial.C (c j) := by
  obtain ⟨c, hc⟩ := exists_left_span_of_monic_seq
    (fun n ↦ isMonicMatrixPolyDeg_transposePoly.mpr (hQ n)) d (transposePoly F)
    (fun k hk ↦ by rw [coeff_transposePoly, hF k hk, Matrix.transpose_zero])
  refine ⟨fun j ↦ (c j)ᵀ, ?_⟩; ext k r s
  have hk := congr_fun (congr_fun (congr_arg (fun P ↦ (P.coeff k)ᵀ) hc) r) s
  rw [coeff_transposePoly, Matrix.transpose_transpose] at hk
  rw [hk, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Matrix.transpose_apply,
    Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
  change ((c j * (transposePoly (Q j)).coeff k)ᵀ) r s = _
  rw [Matrix.transpose_mul, coeff_transposePoly, Matrix.transpose_transpose]

private lemma momentPairing_left_of_le {μ : ℕ → Matrix ι ι R} {PL : ℕ → (Matrix ι ι R)[X]}
    {Cinv : ℕ → Matrix ι ι R} (hL : IsLeftMonicOrthogonal μ PL Cinv) {Q : (Matrix ι ι R)[X]}
    {n m : ℕ} (hQ : ∀ k > m, Q.coeff k = 0) (hmn : m ≤ n) :
    momentPairing μ (PL n) Q = if m = n then Cinv n * Q.coeff m else 0 := by
  conv_lhs => rw [poly_eq_sum_range_mul_C hQ]
  rw [momentPairing_sum_right]
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp only [↓reduceIte]; rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [momentPairing_mul_C_right, hL.2.2.1 m k (Finset.mem_range.mp hk), zero_mul],
      zero_add, momentPairing_mul_C_right, hL.2.2.2 m]
  · simp only [hlt.ne, ↓reduceIte]; exact Finset.sum_eq_zero fun k hk ↦ by
      rw [momentPairing_mul_C_right,
        hL.2.2.1 n k (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hlt), zero_mul]

/-- If `(PL, CinvL)` is left monic orthogonal and `(PR, CinvR)` is right monic orthogonal with
respect to `μ`, then `CinvL = CinvR`. -/
theorem normingInv_eq_of_left_right_orthogonal {μ : ℕ → Matrix ι ι R}
    {PL PR : ℕ → (Matrix ι ι R)[X]} {CinvL CinvR : ℕ → Matrix ι ι R}
    (hL : IsLeftMonicOrthogonal μ PL CinvL) (hR : IsRightMonicOrthogonal μ PR CinvR) :
    CinvL = CinvR := by
  ext n : 1
  have h1 : momentPairing μ (PL n) (PR n) = CinvL n := by
    simpa [(hR.1 n).1] using momentPairing_left_of_le hL (hR.1 n).2 le_rfl
  have h2 : momentPairing (fun k ↦ (μ k)ᵀ) (transposePoly (PR n)) (transposePoly (PL n)) =
      (CinvR n)ᵀ := by
    simpa [(isMonicMatrixPolyDeg_transposePoly.mpr (hL.1 n)).1] using
      momentPairing_left_of_le (isRightMonicOrthogonal_iff_transpose.mp hR)
        (isMonicMatrixPolyDeg_transposePoly.mpr (hL.1 n)).2 le_rfl
  rw [← momentPairing_transpose, h1] at h2; simpa using congr_arg Matrix.transpose h2

/-- Left monic orthogonality of `(PL, CinvL)` and right monic orthogonality of `(PR, CinvR)` imply
biorthogonality of `(PL, PR, CinvL)`. -/
theorem isBiorthogonalMatrixPolySeq_of_left_right_orthogonal {μ : ℕ → Matrix ι ι R}
    {PL PR : ℕ → (Matrix ι ι R)[X]} {CinvL CinvR : ℕ → Matrix ι ι R}
    (hL : IsLeftMonicOrthogonal μ PL CinvL) (hR : IsRightMonicOrthogonal μ PR CinvR) :
    IsBiorthogonalMatrixPolySeq μ PL PR CinvL := by
  obtain rfl := normingInv_eq_of_left_right_orthogonal hL hR
  refine ⟨hL.1, hR.1, hL.2.1, fun n m ↦ ?_⟩
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · simp [hmn.ne', momentPairing_left_of_le hL (hR.1 m).2 hmn.le, hmn.ne]
  · simpa [(hR.1 m).1] using momentPairing_left_of_le hL (hR.1 m).2 le_rfl
  · have htr : (momentPairing μ (PL n) (PR m))ᵀ = 0 := by
      rw [momentPairing_transpose]
      simpa [hnm.ne] using momentPairing_left_of_le (isRightMonicOrthogonal_iff_transpose.mp hR)
        (isMonicMatrixPolyDeg_transposePoly.mpr (hL.1 n)).2 hnm.le
    simp only [hnm.ne, ↓reduceIte]
    rw [← Matrix.transpose_transpose (momentPairing μ (PL n) (PR m)), htr, Matrix.transpose_zero]

/-- Any biorthogonal monic matrix polynomial sequence is left monic orthogonal. -/
theorem IsBiorthogonalMatrixPolySeq.isLeftMonicOrthogonal {μ : ℕ → Matrix ι ι R}
    {PL PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R}
    (h : IsBiorthogonalMatrixPolySeq μ PL PR Cinv) : IsLeftMonicOrthogonal μ PL Cinv := by
  refine ⟨h.1, h.2.2.1, fun n k hkn ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_right_span_of_monic_seq h.2.1 k (Polynomial.X ^ k)
      (fun j hj ↦ by simp [Nat.ne_of_gt hj])
    rw [hc, momentPairing_sum_right]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [h.2.2.2 n j,
        Nat.ne_of_gt (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hkn)]
  · rcases n with _ | n
    · have h0 : PR 0 = 1 := by
        ext k; rcases eq_or_ne k 0 with rfl | hk
        · simp [(h.2.1 0).1]
        · simp [(h.2.1 0).2 k (Nat.pos_of_ne_zero hk), Polynomial.coeff_one, hk]
      simpa [h0] using h.2.2.2 0 0
    · let rem : (Matrix ι ι R)[X] := Polynomial.X ^ (n + 1) - PR (n + 1)
      have hrem : ∀ j > n, rem.coeff j = 0 := fun j hj ↦ by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hj'
        · simp [rem, (h.2.1 (n + 1)).1]
        · simp [rem, Nat.ne_of_gt hj', (h.2.1 (n + 1)).2 j hj']
      obtain ⟨c, hc⟩ := exists_right_span_of_monic_seq h.2.1 n rem hrem
      rw [show (Polynomial.X : (Matrix ι ι R)[X]) ^ (n + 1) = PR (n + 1) + rem by simp [rem],
        momentPairing_add_right, hc, momentPairing_sum_right, Finset.sum_eq_zero fun j hj ↦ by
          simp [h.2.2.2 (n + 1) j, Nat.ne_of_gt (Finset.mem_range.mp hj)],
        add_zero, h.2.2.2 (n + 1) (n + 1)]; simp

/-- Any biorthogonal monic matrix polynomial sequence is right monic orthogonal. -/
theorem IsBiorthogonalMatrixPolySeq.isRightMonicOrthogonal {μ : ℕ → Matrix ι ι R}
    {PL PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R}
    (h : IsBiorthogonalMatrixPolySeq μ PL PR Cinv) : IsRightMonicOrthogonal μ PR Cinv :=
  isRightMonicOrthogonal_iff_transpose.mpr
    (isBiorthogonalMatrixPolySeq_transpose h).isLeftMonicOrthogonal

/-- Equivalence between biorthogonality and simultaneous left and right monic orthogonality. -/
theorem isBiorthogonalMatrixPolySeq_iff_left_and_right {μ : ℕ → Matrix ι ι R}
    {PL PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R} :
    IsBiorthogonalMatrixPolySeq μ PL PR Cinv ↔
      IsLeftMonicOrthogonal μ PL Cinv ∧ IsRightMonicOrthogonal μ PR Cinv :=
  ⟨fun h ↦ ⟨h.isLeftMonicOrthogonal, h.isRightMonicOrthogonal⟩,
    fun ⟨hL, hR⟩ ↦ isBiorthogonalMatrixPolySeq_of_left_right_orthogonal hL hR⟩

/-- Uniqueness of left monic orthogonal sequences whenever a right monic orthogonal sequence
exists. -/
theorem eq_of_isLeftMonicOrthogonal_of_isRightMonicOrthogonal {μ : ℕ → Matrix ι ι R}
    {PL₁ PL₂ PR : ℕ → (Matrix ι ι R)[X]} {Cinv₁ Cinv₂ CinvR : ℕ → Matrix ι ι R}
    (hL₁ : IsLeftMonicOrthogonal μ PL₁ Cinv₁) (hL₂ : IsLeftMonicOrthogonal μ PL₂ Cinv₂)
    (hR : IsRightMonicOrthogonal μ PR CinvR) : PL₁ = PL₂ ∧ Cinv₁ = Cinv₂ := by
  have hbio₁ := isBiorthogonalMatrixPolySeq_of_left_right_orthogonal hL₁ hR
  have hbio₂ := isBiorthogonalMatrixPolySeq_of_left_right_orthogonal hL₂ hR
  refine ⟨?_, (normingInv_eq_of_left_right_orthogonal hL₁ hR).trans
    (normingInv_eq_of_left_right_orthogonal hL₂ hR).symm⟩
  ext n : 1; rcases n with _ | n
  · ext k; rcases eq_or_ne k 0 with rfl | hk
    · rw [(hL₁.1 0).1, (hL₂.1 0).1]
    · rw [(hL₁.1 0).2 k (Nat.pos_of_ne_zero hk), (hL₂.1 0).2 k (Nat.pos_of_ne_zero hk)]
  · let diff := PL₁ (n + 1) - PL₂ (n + 1)
    have hdiff : ∀ k > n, diff.coeff k = 0 := fun k hk ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk'
      · simp [diff, (hL₁.1 (n + 1)).1, (hL₂.1 (n + 1)).1]
      · simp [diff, (hL₁.1 (n + 1)).2 k hk', (hL₂.1 (n + 1)).2 k hk']
    obtain ⟨c, hc⟩ := exists_left_span_of_monic_seq hL₁.1 n diff hdiff
    have hc0 : ∀ m ∈ Finset.range (n + 1), c m = 0 := fun m hm ↦ by
      have hzero : momentPairing μ diff (PR m) = 0 := by
        simp [diff, hbio₁.2.2.2 (n + 1) m, hbio₂.2.2.2 (n + 1) m,
          Nat.ne_of_gt (Finset.mem_range.mp hm)]
      rw [hc, momentPairing_sum_left, Finset.sum_eq_single m
        (fun j _ hjm ↦ by simp [hbio₁.2.2.2 j m, hjm]) (fun hm' ↦ absurd hm hm'),
        momentPairing_C_mul_left, hbio₁.2.2.2 m m] at hzero
      simp only [↓reduceIte] at hzero
      obtain ⟨u, hu⟩ := hL₁.2.1 m
      calc c m = c m * (↑u * ↑u⁻¹) := by simp
        _ = c m * Cinv₁ m * ↑u⁻¹ := by rw [hu, Matrix.mul_assoc]
        _ = 0 := by rw [hzero, zero_mul]
    exact sub_eq_zero.mp (hc.trans (Finset.sum_eq_zero fun m hm ↦ by simp [hc0 m hm]))

/-- Uniqueness of right monic orthogonal sequences whenever a left monic orthogonal sequence
exists. -/
theorem eq_of_isRightMonicOrthogonal_of_isLeftMonicOrthogonal {μ : ℕ → Matrix ι ι R}
    {PL PR₁ PR₂ : ℕ → (Matrix ι ι R)[X]} {CinvL Cinv₁ Cinv₂ : ℕ → Matrix ι ι R}
    (hL : IsLeftMonicOrthogonal μ PL CinvL)
    (hR₁ : IsRightMonicOrthogonal μ PR₁ Cinv₁) (hR₂ : IsRightMonicOrthogonal μ PR₂ Cinv₂) :
    PR₁ = PR₂ ∧ Cinv₁ = Cinv₂ := by
  have hRt : IsRightMonicOrthogonal (fun k ↦ (μ k)ᵀ) (fun n ↦ transposePoly (PL n))
      (fun n ↦ (CinvL n)ᵀ) := by
    rw [isRightMonicOrthogonal_iff_transpose]; simpa [transposePoly_involutive] using hL
  obtain ⟨hPt, hCt⟩ := eq_of_isLeftMonicOrthogonal_of_isRightMonicOrthogonal
    (isRightMonicOrthogonal_iff_transpose.mp hR₁)
    (isRightMonicOrthogonal_iff_transpose.mp hR₂) hRt
  refine ⟨funext fun n ↦ ?_, funext fun n ↦ ?_⟩
  · rw [← transposePoly_involutive (PR₁ n), ← transposePoly_involutive (PR₂ n), congr_fun hPt n]
  · rw [← Matrix.transpose_transpose (Cinv₁ n), ← Matrix.transpose_transpose (Cinv₂ n),
      congr_fun hCt n]

/-- Full uniqueness of biorthogonal monic matrix polynomial sequences `(PL, PR, Cinv)`. -/
theorem eq_of_isBiorthogonalMatrixPolySeq {μ : ℕ → Matrix ι ι R}
    {PL₁ PR₁ PL₂ PR₂ : ℕ → (Matrix ι ι R)[X]} {Cinv₁ Cinv₂ : ℕ → Matrix ι ι R}
    (h₁ : IsBiorthogonalMatrixPolySeq μ PL₁ PR₁ Cinv₁)
    (h₂ : IsBiorthogonalMatrixPolySeq μ PL₂ PR₂ Cinv₂) :
    PL₁ = PL₂ ∧ PR₁ = PR₂ ∧ Cinv₁ = Cinv₂ :=
  ⟨(eq_of_isLeftMonicOrthogonal_of_isRightMonicOrthogonal
      h₁.isLeftMonicOrthogonal h₂.isLeftMonicOrthogonal h₁.isRightMonicOrthogonal).1,
   (eq_of_isRightMonicOrthogonal_of_isLeftMonicOrthogonal
      h₁.isLeftMonicOrthogonal h₁.isRightMonicOrthogonal h₂.isRightMonicOrthogonal).1,
   (eq_of_isLeftMonicOrthogonal_of_isRightMonicOrthogonal
      h₁.isLeftMonicOrthogonal h₂.isLeftMonicOrthogonal h₁.isRightMonicOrthogonal).2⟩

/-- Constructive `n`-th left monic matrix orthogonal polynomial from the block Hankel system. -/
noncomputable def leftMonicOrthogonalPoly (μ : ℕ → Matrix ι ι R) : ℕ → (Matrix ι ι R)[X]
  | 0 => 1
  | n + 1 => Polynomial.X ^ (n + 1) + ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ)
      (Matrix.of fun r s ↦
        -((Matrix.of fun r' (q : Fin (n + 1) × ι) ↦ μ ((n + 1) + (q.1 : ℕ)) r' q.2) *
          (blockHankelMatrix μ n)⁻¹) r (k, s))

/-- Constructive `n`-th right monic matrix orthogonal polynomial from the block Hankel system. -/
noncomputable def rightMonicOrthogonalPoly (μ : ℕ → Matrix ι ι R) : ℕ → (Matrix ι ι R)[X]
  | 0 => 1
  | n + 1 => Polynomial.X ^ (n + 1) + ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ)
      (Matrix.of fun r s ↦
        -((blockHankelMatrix μ n)⁻¹ *
          Matrix.of fun (p : Fin (n + 1) × ι) s' ↦ μ ((p.1 : ℕ) + (n + 1)) p.2 s') (k, r) s)

/-- Constructive `n`-th inverse norming matrix `C_n⁻¹` via Schur complement. -/
noncomputable def normingInvMatrix (μ : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => μ 0
  | n + 1 => μ (2 * (n + 1)) -
      (Matrix.of fun r (q : Fin (n + 1) × ι) ↦ μ ((n + 1) + (q.1 : ℕ)) r q.2) *
        (blockHankelMatrix μ n)⁻¹ *
        Matrix.of fun (p : Fin (n + 1) × ι) s ↦ μ ((p.1 : ℕ) + (n + 1)) p.2 s

/-- Constructive `n`-th norming matrix `C_n = (C_n⁻¹)⁻¹`. -/
noncomputable def normingMatrix (μ : ℕ → Matrix ι ι R) (n : ℕ) : Matrix ι ι R :=
  (normingInvMatrix μ n)⁻¹

theorem normingMatrix_def (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    normingMatrix μ n = (normingInvMatrix μ n)⁻¹ := by rfl

@[simp, grind =] theorem leftMonicOrthogonalPoly_zero (μ : ℕ → Matrix ι ι R) :
    leftMonicOrthogonalPoly μ 0 = 1 := by rfl

@[simp, grind =] theorem rightMonicOrthogonalPoly_zero (μ : ℕ → Matrix ι ι R) :
    rightMonicOrthogonalPoly μ 0 = 1 := by rfl

@[simp, grind =] theorem normingInvMatrix_zero (μ : ℕ → Matrix ι ι R) :
    normingInvMatrix μ 0 = μ 0 := by rfl

/-- Degree-`(n + 1)` recursive Schur-complement formula for `leftMonicOrthogonalPoly`. -/
theorem leftMonicOrthogonalPoly_succ (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    leftMonicOrthogonalPoly μ (n + 1) = Polynomial.X ^ (n + 1) +
      ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ)
        (Matrix.of fun r s ↦
          -((Matrix.of fun r' (q : Fin (n + 1) × ι) ↦ μ ((n + 1) + (q.1 : ℕ)) r' q.2) *
            (blockHankelMatrix μ n)⁻¹) r (k, s)) := by rfl

/-- Degree-`(n + 1)` recursive Schur-complement formula for `rightMonicOrthogonalPoly`. -/
theorem rightMonicOrthogonalPoly_succ (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    rightMonicOrthogonalPoly μ (n + 1) = Polynomial.X ^ (n + 1) +
      ∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ)
        (Matrix.of fun r s ↦
          -((blockHankelMatrix μ n)⁻¹ *
            Matrix.of fun (p : Fin (n + 1) × ι) s' ↦ μ ((p.1 : ℕ) + (n + 1)) p.2 s') (k, r) s) := by
  rfl

/-- Degree-`(n + 1)` Schur-complement formula for `normingInvMatrix`. -/
theorem normingInvMatrix_succ (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    normingInvMatrix μ (n + 1) = μ (2 * (n + 1)) -
      (Matrix.of fun r (q : Fin (n + 1) × ι) ↦ μ ((n + 1) + (q.1 : ℕ)) r q.2) *
        (blockHankelMatrix μ n)⁻¹ *
        Matrix.of fun (p : Fin (n + 1) × ι) s ↦ μ ((p.1 : ℕ) + (n + 1)) p.2 s := by rfl

private lemma rightMonicOrthogonalPoly_eq_transpose (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    rightMonicOrthogonalPoly μ n = transposePoly (leftMonicOrthogonalPoly (fun m ↦ (μ m)ᵀ) n) := by
  rcases n with _ | n
  · ext k r s; rw [coeff_transposePoly, rightMonicOrthogonalPoly_zero,
      leftMonicOrthogonalPoly_zero, Polynomial.coeff_one]
    split_ifs <;> simp [Matrix.one_apply, eq_comm]
  · ext m r s
    rw [coeff_transposePoly, rightMonicOrthogonalPoly, leftMonicOrthogonalPoly,
      Polynomial.coeff_add, Polynomial.coeff_add, Matrix.transpose_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      show ((if m = n + 1 then (1 : Matrix ι ι R) else 0)ᵀ) = if m = n + 1 then 1 else 0 by
        split_ifs <;> simp,
      blockHankelMatrix_transpose, ← Matrix.transpose_nonsing_inv, Matrix.add_apply,
      Matrix.add_apply]; congr 1
    rw [Matrix.transpose_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]; split_ifs with hmk
    · simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [mul_comm, Nat.add_comm (n + 1)]
    · simp

/-- Every `leftMonicOrthogonalPoly μ n` is monic of exact degree `n`. -/
theorem isMonicMatrixPolyDeg_leftMonicOrthogonalPoly (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    IsMonicMatrixPolyDeg (leftMonicOrthogonalPoly μ n) n := by
  rcases n with _ | n
  · exact ⟨by simp, fun k hk ↦ by simp [Polynomial.coeff_one, Nat.ne_of_gt hk]⟩
  · refine ⟨?_, fun m hm ↦ ?_⟩ <;>
      rw [leftMonicOrthogonalPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff]
    · simp only [↓reduceIte]; rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [Polynomial.coeff_monomial]; simp [Nat.ne_of_lt k.isLt], add_zero]
    · simp only [Nat.ne_of_gt hm, ↓reduceIte, zero_add]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Polynomial.coeff_monomial]; simp [Nat.ne_of_lt (k.isLt.trans hm)]

/-- Every `rightMonicOrthogonalPoly μ n` is monic of exact degree `n`. -/
theorem isMonicMatrixPolyDeg_rightMonicOrthogonalPoly (μ : ℕ → Matrix ι ι R) (n : ℕ) :
    IsMonicMatrixPolyDeg (rightMonicOrthogonalPoly μ n) n :=
  rightMonicOrthogonalPoly_eq_transpose μ n ▸
    isMonicMatrixPolyDeg_transposePoly.mpr (isMonicMatrixPolyDeg_leftMonicOrthogonalPoly _ n)

@[simp, grind =] theorem det_blockHankelMatrix_zero (μ : ℕ → Matrix ι ι R) :
    (blockHankelMatrix μ 0).det = (μ 0).det := by
  rw [← Matrix.det_submatrix_equiv_self (blockZeroEquiv ι)]; congr 1

/-- Schur-complement determinant recursion whenever `IsUnit (blockHankelMatrix μ n).det`. -/
theorem det_blockHankelMatrix_succ_of_isUnit_det {μ : ℕ → Matrix ι ι R} {n : ℕ}
    (hUn : IsUnit (blockHankelMatrix μ n).det) :
    (blockHankelMatrix μ (n + 1)).det =
      (blockHankelMatrix μ n).det * (normingInvMatrix μ (n + 1)).det := by
  let U := blockHankelMatrix μ n
  let V : Matrix (Fin (n + 1) × ι) ι R := Matrix.of fun p s ↦ μ ((p.1 : ℕ) + (n + 1)) p.2 s
  let W : Matrix ι (Fin (n + 1) × ι) R := Matrix.of fun r q ↦ μ ((n + 1) + (q.1 : ℕ)) r q.2
  have hsub : (blockHankelMatrix μ (n + 1)).submatrix (blockSplitEquiv n ι)
      (blockSplitEquiv n ι) = Matrix.fromBlocks U V W (μ (2 * (n + 1))) := by
    ext (⟨j, r⟩ | r) (⟨k, s⟩ | s) <;> simp [blockSplitEquiv, blockHankelMatrix, U, V, W, two_mul]
  have hfac : Matrix.fromBlocks U V W (μ (2 * (n + 1))) = Matrix.fromBlocks 1 0 (W * U⁻¹) 1 *
      Matrix.fromBlocks U 0 0 (normingInvMatrix μ (n + 1)) * Matrix.fromBlocks 1 (U⁻¹ * V) 0 1 := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one, U.nonsing_inv_mul_cancel_right W hUn,
      U.mul_nonsing_inv_cancel_left V hUn]
    congr 1; rw [normingInvMatrix, ← Matrix.mul_assoc]; abel
  rw [← Matrix.det_submatrix_equiv_self (blockSplitEquiv n ι), hsub, hfac, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁]; simp only [Matrix.det_one, one_mul, mul_one]; rfl

/-- Schur-complement determinant recursion for a regular moment sequence `μ`. -/
theorem det_blockHankelMatrix_succ {μ : ℕ → Matrix ι ι R} (hreg : IsRegularMomentSeq μ) (n : ℕ) :
    (blockHankelMatrix μ (n + 1)).det =
      (blockHankelMatrix μ n).det * (normingInvMatrix μ (n + 1)).det :=
  det_blockHankelMatrix_succ_of_isUnit_det (hreg n)

/-- Under regularity of `μ`, every `normingInvMatrix μ n` is a unit in `Matrix ι ι R`. -/
theorem isUnit_normingInvMatrix {μ : ℕ → Matrix ι ι R} (hreg : IsRegularMomentSeq μ) (n : ℕ) :
    IsUnit (normingInvMatrix μ n) := by
  rw [Matrix.isUnit_iff_isUnit_det]; rcases n with _ | n
  · simpa [normingInvMatrix_zero, det_blockHankelMatrix_zero] using hreg 0
  · have hsucc := hreg (n + 1); rw [det_blockHankelMatrix_succ hreg n] at hsucc
    exact isUnit_of_mul_isUnit_right hsucc

/-- Under regularity of `μ`, every `normingMatrix μ n` is a unit in `Matrix ι ι R`. -/
theorem isUnit_normingMatrix {μ : ℕ → Matrix ι ι R} (hreg : IsRegularMomentSeq μ) (n : ℕ) :
    IsUnit (normingMatrix μ n) := by
  have hdet := (normingInvMatrix μ n).isUnit_iff_isUnit_det.mp (isUnit_normingInvMatrix hreg n)
  exact ⟨⟨normingMatrix μ n, normingInvMatrix μ n,
    (normingInvMatrix μ n).nonsing_inv_mul hdet, (normingInvMatrix μ n).mul_nonsing_inv hdet⟩, rfl⟩

/-- `C_n · C_n⁻¹ = 1` for a regular moment sequence `μ`. -/
theorem normingMatrix_mul_normingInvMatrix {μ : ℕ → Matrix ι ι R}
    (hreg : IsRegularMomentSeq μ) (n : ℕ) : normingMatrix μ n * normingInvMatrix μ n = 1 :=
  (normingInvMatrix μ n).nonsing_inv_mul
    ((normingInvMatrix μ n).isUnit_iff_isUnit_det.mp (isUnit_normingInvMatrix hreg n))

/-- `C_n⁻¹ · C_n = 1` for a regular moment sequence `μ`. -/
theorem normingInvMatrix_mul_normingMatrix {μ : ℕ → Matrix ι ι R}
    (hreg : IsRegularMomentSeq μ) (n : ℕ) : normingInvMatrix μ n * normingMatrix μ n = 1 :=
  (normingInvMatrix μ n).mul_nonsing_inv
    ((normingInvMatrix μ n).isUnit_iff_isUnit_det.mp (isUnit_normingInvMatrix hreg n))

/-- Constructive left monic orthogonality of `(leftMonicOrthogonalPoly μ, normingInvMatrix μ)`. -/
theorem isLeftMonicOrthogonal_of_isRegularMomentSeq {μ : ℕ → Matrix ι ι R}
    (hreg : IsRegularMomentSeq μ) :
    IsLeftMonicOrthogonal μ (leftMonicOrthogonalPoly μ) (normingInvMatrix μ) := by
  have hblk : ∀ (n m : ℕ) (M : Matrix ι (Fin (n + 1) × ι) R),
      (∑ k : Fin (n + 1), Matrix.of (fun r' s ↦ -M r' (k, s)) * μ ((k : ℕ) + m)) =
        -(M * Matrix.of fun (p : Fin (n + 1) × ι) s ↦ μ ((p.1 : ℕ) + m) p.2 s) := fun n m M ↦ by
    ext r c; rw [Matrix.sum_apply, Matrix.neg_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    rw [← Finset.sum_product', Finset.univ_product_univ]
  refine ⟨isMonicMatrixPolyDeg_leftMonicOrthogonalPoly μ, isUnit_normingInvMatrix hreg,
    fun n j hjn ↦ ?_, fun n ↦ ?_⟩
  · rcases n with _ | n
    · exact absurd hjn (Nat.not_lt_zero j)
    · let jf : Fin (n + 1) := ⟨j, hjn⟩
      let W : Matrix ι (Fin (n + 1) × ι) R := Matrix.of fun r q ↦ μ ((n + 1) + (q.1 : ℕ)) r q.2
      change momentPairing μ (leftMonicOrthogonalPoly μ (n + 1)) (Polynomial.X ^ (jf : ℕ)) = 0
      simp only [leftMonicOrthogonalPoly, momentPairing_add_left, momentPairing_sum_left,
        Polynomial.X_pow_eq_monomial, momentPairing_monomial, one_mul, mul_one]
      rw [hblk n jf]
      have h2 : W * (blockHankelMatrix μ n)⁻¹ *
          Matrix.of (fun (p : Fin (n + 1) × ι) s ↦ μ ((p.1 : ℕ) + (jf : ℕ)) p.2 s) =
          Matrix.of (fun r s ↦ W r (jf, s)) := by
        have hc := (blockHankelMatrix μ n).nonsing_inv_mul_cancel_right W (hreg n)
        ext r' s'
        simpa [Matrix.mul_apply, blockHankelMatrix] using congr_fun (congr_fun hc r') (jf, s')
      rw [h2]; ext r c; simp [W]
  · rcases n with _ | n
    · simp
    · simp only [leftMonicOrthogonalPoly, momentPairing_add_left, momentPairing_sum_left,
        Polynomial.X_pow_eq_monomial, momentPairing_monomial, one_mul, mul_one]
      rw [hblk n (n + 1), normingInvMatrix, two_mul, sub_eq_add_neg]

/-- Constructive right monic orthogonality of `(rightMonicOrthogonalPoly μ, normingInvMatrix μ)`. -/
theorem isRightMonicOrthogonal_of_isRegularMomentSeq {μ : ℕ → Matrix ι ι R}
    (hreg : IsRegularMomentSeq μ) :
    IsRightMonicOrthogonal μ (rightMonicOrthogonalPoly μ) (normingInvMatrix μ) := by
  have hregt : IsRegularMomentSeq (fun m ↦ (μ m)ᵀ) := fun n ↦ by
    rw [blockHankelMatrix_transpose, Matrix.det_transpose]; exact hreg n
  have hC : (fun n ↦ (normingInvMatrix μ n)ᵀ) = normingInvMatrix (fun m ↦ (μ m)ᵀ) := by
    ext n r s; rcases n with _ | n
    · rw [normingInvMatrix_zero, normingInvMatrix_zero]
    · have hV : (Matrix.of fun (p : Fin (n + 1) × ι) s' ↦ μ ((p.1 : ℕ) + (n + 1)) p.2 s')ᵀ =
          Matrix.of fun r' (q : Fin (n + 1) × ι) ↦ (μ ((n + 1) + (q.1 : ℕ)))ᵀ r' q.2 := by
        ext r' ⟨q, u⟩; simp [Nat.add_comm]
      have hW : (Matrix.of fun r' (q : Fin (n + 1) × ι) ↦ μ ((n + 1) + (q.1 : ℕ)) r' q.2)ᵀ =
          Matrix.of fun (p : Fin (n + 1) × ι) s' ↦ (μ ((p.1 : ℕ) + (n + 1)))ᵀ p.2 s' := by
        ext ⟨p, u⟩ s'; simp [Nat.add_comm]
      have hsub : ((Matrix.of fun r' (q : Fin (n + 1) × ι) ↦ μ ((n + 1) + (q.1 : ℕ)) r' q.2) *
          (blockHankelMatrix μ n)⁻¹ *
          Matrix.of fun (p : Fin (n + 1) × ι) s' ↦ μ ((p.1 : ℕ) + (n + 1)) p.2 s')ᵀ =
          (Matrix.of fun r' (q : Fin (n + 1) × ι) ↦ (μ ((n + 1) + (q.1 : ℕ)))ᵀ r' q.2) *
            (blockHankelMatrix (fun m ↦ (μ m)ᵀ) n)⁻¹ *
            Matrix.of fun (p : Fin (n + 1) × ι) s' ↦ (μ ((p.1 : ℕ) + (n + 1)))ᵀ p.2 s' := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
          ← blockHankelMatrix_transpose, hV, hW, ← Matrix.mul_assoc]
      rw [normingInvMatrix, normingInvMatrix, Matrix.transpose_sub, Matrix.sub_apply,
        Matrix.sub_apply, hsub]
  rw [isRightMonicOrthogonal_iff_transpose, show (fun n ↦ transposePoly
      (rightMonicOrthogonalPoly μ n)) = leftMonicOrthogonalPoly (fun m ↦ (μ m)ᵀ) from
    funext fun n ↦ by rw [rightMonicOrthogonalPoly_eq_transpose, transposePoly_involutive], hC]
  exact isLeftMonicOrthogonal_of_isRegularMomentSeq hregt

/-- Constructive biorthogonality under regularity of `μ`. -/
theorem isBiorthogonalMatrixPolySeq_of_isRegularMomentSeq {μ : ℕ → Matrix ι ι R}
    (hreg : IsRegularMomentSeq μ) :
    IsBiorthogonalMatrixPolySeq μ (leftMonicOrthogonalPoly μ) (rightMonicOrthogonalPoly μ)
      (normingInvMatrix μ) :=
  isBiorthogonalMatrixPolySeq_of_left_right_orthogonal
    (isLeftMonicOrthogonal_of_isRegularMomentSeq hreg)
    (isRightMonicOrthogonal_of_isRegularMomentSeq hreg)

/-- Uniqueness of left monic orthogonal sequences for a regular moment sequence `μ`. -/
theorem eq_of_isLeftMonicOrthogonal {μ : ℕ → Matrix ι ι R} (hreg : IsRegularMomentSeq μ)
    {PL : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R} (hL : IsLeftMonicOrthogonal μ PL Cinv) :
    PL = leftMonicOrthogonalPoly μ ∧ Cinv = normingInvMatrix μ :=
  eq_of_isLeftMonicOrthogonal_of_isRightMonicOrthogonal hL
    (isLeftMonicOrthogonal_of_isRegularMomentSeq hreg)
    (isRightMonicOrthogonal_of_isRegularMomentSeq hreg)

/-- Uniqueness of right monic orthogonal sequences for a regular moment sequence `μ`. -/
theorem eq_of_isRightMonicOrthogonal {μ : ℕ → Matrix ι ι R} (hreg : IsRegularMomentSeq μ)
    {PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R}
    (hR : IsRightMonicOrthogonal μ PR Cinv) :
    PR = rightMonicOrthogonalPoly μ ∧ Cinv = normingInvMatrix μ :=
  eq_of_isRightMonicOrthogonal_of_isLeftMonicOrthogonal
    (isLeftMonicOrthogonal_of_isRegularMomentSeq hreg) hR
    (isRightMonicOrthogonal_of_isRegularMomentSeq hreg)
end Biorthogonal

/-! ### 5. Gauss–Borel block LDU factorization -/

section DiagBlock
variable {ι R : Type*} [Zero R]

/-- Block-diagonal matrix `diag(D 0, ..., D n)` indexed by `Fin (n + 1) × ι`. -/
def diagBlockMatrix (D : ℕ → Matrix ι ι R) (n : ℕ) :
    Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R :=
  Matrix.of fun p q ↦ if (p.1 : ℕ) = (q.1 : ℕ) then D p.1 p.2 q.2 else 0

theorem diagBlockMatrix_def (D : ℕ → Matrix ι ι R) (n : ℕ) :
    diagBlockMatrix D n = Matrix.of fun p q ↦ if (p.1 : ℕ) = (q.1 : ℕ) then D p.1 p.2 q.2 else 0 :=
  by rfl

@[simp, grind =] theorem diagBlockMatrix_apply (D : ℕ → Matrix ι ι R) (n : ℕ)
    (p q : Fin (n + 1) × ι) :
    diagBlockMatrix D n p q = if (p.1 : ℕ) = (q.1 : ℕ) then D p.1 p.2 q.2 else 0 := by rfl
end DiagBlock

section GaussBorel
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Lower block-triangular Taylor coefficient matrix `P_n^L = [[X^q] (PL p)]_{0 ≤ p, q ≤ n}`. -/
def leftTaylorBlockMatrix (PL : ℕ → (Matrix ι ι R)[X]) (n : ℕ) :
    Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R :=
  Matrix.of fun p q ↦ (PL p.1).coeff q.1 p.2 q.2

theorem leftTaylorBlockMatrix_def (PL : ℕ → (Matrix ι ι R)[X]) (n : ℕ) :
    leftTaylorBlockMatrix PL n = Matrix.of fun p q ↦ (PL p.1).coeff q.1 p.2 q.2 := by rfl

@[simp, grind =] theorem leftTaylorBlockMatrix_apply (PL : ℕ → (Matrix ι ι R)[X]) (n : ℕ)
    (p q : Fin (n + 1) × ι) : leftTaylorBlockMatrix PL n p q = (PL p.1).coeff q.1 p.2 q.2 := by rfl

/-- Upper block-triangular Taylor coefficient matrix `P_n^R = [[X^p] (PR q)]_{0 ≤ p, q ≤ n}`. -/
def rightTaylorBlockMatrix (PR : ℕ → (Matrix ι ι R)[X]) (n : ℕ) :
    Matrix (Fin (n + 1) × ι) (Fin (n + 1) × ι) R :=
  Matrix.of fun p q ↦ (PR q.1).coeff p.1 p.2 q.2

theorem rightTaylorBlockMatrix_def (PR : ℕ → (Matrix ι ι R)[X]) (n : ℕ) :
    rightTaylorBlockMatrix PR n = Matrix.of fun p q ↦ (PR q.1).coeff p.1 p.2 q.2 := by rfl

@[simp, grind =] theorem rightTaylorBlockMatrix_apply (PR : ℕ → (Matrix ι ι R)[X]) (n : ℕ)
    (p q : Fin (n + 1) × ι) : rightTaylorBlockMatrix PR n p q = (PR q.1).coeff p.1 p.2 q.2 := by rfl

/-- `leftTaylorBlockMatrix PL n` is block lower unitriangular and has determinant `1`. -/
theorem det_leftTaylorBlockMatrix {PL : ℕ → (Matrix ι ι R)[X]}
    (hPL : ∀ k, IsMonicMatrixPolyDeg (PL k) k) (n : ℕ) : (leftTaylorBlockMatrix PL n).det = 1 := by
  induction n with
  | zero =>
    rw [← Matrix.det_submatrix_equiv_self (blockZeroEquiv ι), show
      (leftTaylorBlockMatrix PL 0).submatrix (blockZeroEquiv ι) (blockZeroEquiv ι) = 1 from by
        ext r s; simpa [blockZeroEquiv, leftTaylorBlockMatrix] using
          congr_fun (congr_fun (hPL 0).1 r) s, Matrix.det_one]
  | succ n ih =>
    rw [← Matrix.det_submatrix_equiv_self (blockSplitEquiv n ι)]
    have hblk : (leftTaylorBlockMatrix PL (n + 1)).submatrix (blockSplitEquiv n ι)
        (blockSplitEquiv n ι) = Matrix.fromBlocks (leftTaylorBlockMatrix PL n) 0
          (Matrix.of fun r q ↦ (PL (n + 1)).coeff q.1 r q.2) 1 := by
      ext (⟨j, r⟩ | r) (⟨k, s⟩ | s)
      · rfl
      · simp [blockSplitEquiv, leftTaylorBlockMatrix, (hPL j).2 (n + 1) j.isLt]
      · rfl
      · simpa [blockSplitEquiv, leftTaylorBlockMatrix] using
          congr_fun (congr_fun (hPL (n + 1)).1 r) s
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, ih, Matrix.det_one, mul_one]

/-- `rightTaylorBlockMatrix PR n` is block upper unitriangular and has determinant `1`. -/
theorem det_rightTaylorBlockMatrix {PR : ℕ → (Matrix ι ι R)[X]}
    (hPR : ∀ k, IsMonicMatrixPolyDeg (PR k) k) (n : ℕ) : (rightTaylorBlockMatrix PR n).det = 1 := by
  have htr : (rightTaylorBlockMatrix PR n)ᵀ =
      leftTaylorBlockMatrix (fun k ↦ transposePoly (PR k)) n := by
    ext p q; simp [rightTaylorBlockMatrix, leftTaylorBlockMatrix, coeff_transposePoly]
  rw [← Matrix.det_transpose, htr]
  exact det_leftTaylorBlockMatrix (fun k ↦ isMonicMatrixPolyDeg_transposePoly.mpr (hPR k)) n

/-- `leftTaylorBlockMatrix PL n` is invertible when each `PL k` is monic of exact degree `k`. -/
theorem isUnit_leftTaylorBlockMatrix {PL : ℕ → (Matrix ι ι R)[X]}
    (hPL : ∀ k, IsMonicMatrixPolyDeg (PL k) k) (n : ℕ) : IsUnit (leftTaylorBlockMatrix PL n) :=
  (leftTaylorBlockMatrix PL n).isUnit_iff_isUnit_det.mpr
    (by rw [det_leftTaylorBlockMatrix hPL n]; exact isUnit_one)

/-- `rightTaylorBlockMatrix PR n` is invertible when each `PR k` is monic of exact degree `k`. -/
theorem isUnit_rightTaylorBlockMatrix {PR : ℕ → (Matrix ι ι R)[X]}
    (hPR : ∀ k, IsMonicMatrixPolyDeg (PR k) k) (n : ℕ) : IsUnit (rightTaylorBlockMatrix PR n) :=
  (rightTaylorBlockMatrix PR n).isUnit_iff_isUnit_det.mpr
    (by rw [det_rightTaylorBlockMatrix hPR n]; exact isUnit_one)

/-- The determinant of `diagBlockMatrix D n` is `∏ k : Fin (n + 1), (D k).det`. -/
@[simp, grind =] theorem det_diagBlockMatrix (D : ℕ → Matrix ι ι R) (n : ℕ) :
    (diagBlockMatrix D n).det = ∏ k : Fin (n + 1), (D k).det := by
  induction n with
  | zero => rw [← Matrix.det_submatrix_equiv_self (blockZeroEquiv ι), Fin.prod_univ_one]; congr 1
  | succ n ih =>
    rw [← Matrix.det_submatrix_equiv_self (blockSplitEquiv n ι)]
    have hblk : (diagBlockMatrix D (n + 1)).submatrix (blockSplitEquiv n ι)
        (blockSplitEquiv n ι) = Matrix.fromBlocks (diagBlockMatrix D n) 0 0 (D (n + 1)) := by
      ext (⟨j, r⟩ | r) (⟨k, s⟩ | s)
      · rfl
      · simp [blockSplitEquiv, diagBlockMatrix, Nat.ne_of_lt j.isLt]
      · simp [blockSplitEquiv, diagBlockMatrix, Nat.ne_of_gt k.isLt]
      · simp [blockSplitEquiv, diagBlockMatrix]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, ih, Fin.prod_univ_castSucc (n := n + 1)]; rfl

/-- Matrix-form biorthogonality identity `P_n^L · U_n · P_n^R = diag(C_0⁻¹, ..., C_n⁻¹)`. -/
theorem leftTaylorBlockMatrix_mul_blockHankelMatrix_mul_rightTaylorBlockMatrix
    {μ : ℕ → Matrix ι ι R} {PL PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R}
    (hbio : IsBiorthogonalMatrixPolySeq μ PL PR Cinv) (n : ℕ) :
    leftTaylorBlockMatrix PL n * blockHankelMatrix μ n * rightTaylorBlockMatrix PR n =
      diagBlockMatrix Cinv n := by
  rw [Matrix.mul_assoc]; ext ⟨j, r⟩ ⟨k, s⟩
  have hj : ∀ a > n, (PL j).coeff a = 0 := fun a ha ↦
    (hbio.1 j).2 a (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) ha)
  have hk : ∀ b > n, (PR k).coeff b = 0 := fun b hb ↦
    (hbio.2.1 k).2 b (lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) hb)
  have hpair := congr_fun (congr_fun (hbio.2.2.2 j k) r) s
  rw [momentPairing_eq_sum_range μ (PL j) (PR k) hj hk, Matrix.sum_apply,
    ← Fin.sum_univ_eq_sum_range _ (n + 1)] at hpair
  have hpair' : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      ((PL j).coeff a * μ ((a : ℕ) + (b : ℕ)) * (PR k).coeff b) r s) =
      if (j : ℕ) = (k : ℕ) then Cinv j r s else 0 := by
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hpair |>.trans (by split_ifs <;> rfl)
    rw [Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range _ (n + 1)]
  rw [diagBlockMatrix_apply, ← hpair', Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, leftTaylorBlockMatrix_apply,
    blockHankelMatrix_apply, rightTaylorBlockMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [Finset.sum_mul, ← mul_assoc]; exact Finset.sum_comm

/-- Gauss–Borel block LDU factorization `U_n = (P_n^L)⁻¹ · diag(C_0⁻¹, ..., C_n⁻¹) · (P_n^R)⁻¹`. -/
theorem blockHankelMatrix_eq_gaussBorel
    {μ : ℕ → Matrix ι ι R} {PL PR : ℕ → (Matrix ι ι R)[X]} {Cinv : ℕ → Matrix ι ι R}
    (hbio : IsBiorthogonalMatrixPolySeq μ PL PR Cinv) (n : ℕ) :
    blockHankelMatrix μ n =
      (leftTaylorBlockMatrix PL n)⁻¹ * diagBlockMatrix Cinv n *
        (rightTaylorBlockMatrix PR n)⁻¹ := by
  have hL : IsUnit (leftTaylorBlockMatrix PL n).det := by
    rw [det_leftTaylorBlockMatrix hbio.1 n]; exact isUnit_one
  have hR : IsUnit (rightTaylorBlockMatrix PR n).det := by
    rw [det_rightTaylorBlockMatrix hbio.2.1 n]; exact isUnit_one
  calc blockHankelMatrix μ n
      = (leftTaylorBlockMatrix PL n)⁻¹ * (leftTaylorBlockMatrix PL n * blockHankelMatrix μ n) := by
        rw [← Matrix.mul_assoc, (leftTaylorBlockMatrix PL n).nonsing_inv_mul hL, one_mul]
    _ = (leftTaylorBlockMatrix PL n)⁻¹ *
          (leftTaylorBlockMatrix PL n * blockHankelMatrix μ n * rightTaylorBlockMatrix PR n) *
          (rightTaylorBlockMatrix PR n)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc,
          (rightTaylorBlockMatrix PR n).mul_nonsing_inv hR, mul_one]
    _ = (leftTaylorBlockMatrix PL n)⁻¹ * diagBlockMatrix Cinv n *
          (rightTaylorBlockMatrix PR n)⁻¹ := by
        rw [leftTaylorBlockMatrix_mul_blockHankelMatrix_mul_rightTaylorBlockMatrix hbio n]

/-- `μ` is regular if and only if it admits a biorthogonal monic matrix polynomial sequence. -/
theorem isRegularMomentSeq_iff_exists_biorthogonal {μ : ℕ → Matrix ι ι R} :
    IsRegularMomentSeq μ ↔ ∃ PL PR Cinv, IsBiorthogonalMatrixPolySeq μ PL PR Cinv := by
  refine ⟨fun hreg ↦ ⟨leftMonicOrthogonalPoly μ, rightMonicOrthogonalPoly μ, normingInvMatrix μ,
    isBiorthogonalMatrixPolySeq_of_isRegularMomentSeq hreg⟩, ?_⟩
  rintro ⟨PL, PR, Cinv, hbio⟩ n
  have hdet := congr_arg Matrix.det
    (leftTaylorBlockMatrix_mul_blockHankelMatrix_mul_rightTaylorBlockMatrix hbio n)
  rw [Matrix.det_mul, Matrix.det_mul, det_leftTaylorBlockMatrix hbio.1 n,
    det_rightTaylorBlockMatrix hbio.2.1 n, one_mul, mul_one, det_diagBlockMatrix] at hdet
  rw [hdet]; exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
    fun k _ ↦ (Cinv k).isUnit_iff_isUnit_det.mp (hbio.2.2.1 k)
end GaussBorel

/-! ### 6. Singular and non-diagonal regular `2 × 2` benchmarks over `ℚ` -/

section Benchmarks

/-- Negative benchmark: the constant moment sequence `μ_k = I_2` over `ℚ` is not regular. -/
theorem not_isRegularMomentSeq_const_one_fin_two_rat :
    ¬ IsRegularMomentSeq (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  intro hreg
  have h0 : (blockHankelMatrix (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℚ)) 1).det = 0 :=
    Matrix.det_zero_of_row_eq (i := (0, 0)) (j := (1, 0)) (by decide) (by ext; rfl)
  exact not_isUnit_zero (h0 ▸ hreg 1)

private def swapFinTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = j then 0 else 1

private def chebJacobiStep (v : ℕ → Matrix (Fin 2) (Fin 2) ℚ) : ℕ → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => v 0 * (-swapFinTwo) + v 1 | m + 1 => v m + v (m + 2)

private def chebBasisVec (n : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun j ↦ if j = n then 1 else 0

/-- Non-diagonal Berezanskii–Chebyshev `2 × 2` rational moment sequence on `[-2, 2]`. -/
def chebyshevMatrixMoment (k : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (chebJacobiStep^[k] (chebBasisVec 0)) 0

/-- `chebyshevMatrixMoment 0` is the `2 × 2` identity matrix. -/
@[simp, grind =] theorem chebyshevMatrixMoment_zero : chebyshevMatrixMoment 0 = 1 := by
  simp [chebyshevMatrixMoment, chebBasisVec]

/-- `chebyshevMatrixMoment 1` has nonzero off-diagonal entry `-1`. -/
theorem chebyshevMatrixMoment_one_offDiag : chebyshevMatrixMoment 1 0 1 = -1 := by
  have h1 : chebyshevMatrixMoment 1 = -swapFinTwo := by
    simp [chebyshevMatrixMoment, chebJacobiStep, chebBasisVec]
  rw [h1, Matrix.neg_apply, swapFinTwo, Matrix.of_apply]; decide

private noncomputable def chebMatrixPoly : ℕ → (Matrix (Fin 2) (Fin 2) ℚ)[X]
  | 0 => 1 | 1 => Polynomial.X + Polynomial.C swapFinTwo
  | n + 2 => Polynomial.X * chebMatrixPoly (n + 1) - chebMatrixPoly n

private lemma isMonicMatrixPolyDeg_chebMatrixPoly :
    ∀ n : ℕ, IsMonicMatrixPolyDeg (chebMatrixPoly n) n
  | 0 => ⟨by simp [chebMatrixPoly],
      fun k hk ↦ by simp [chebMatrixPoly, Polynomial.coeff_one, Nat.ne_of_gt hk]⟩
  | 1 => ⟨by simp [chebMatrixPoly], fun k hk ↦ by
      rw [chebMatrixPoly, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      simp [show 1 ≠ k by omega, show k ≠ 0 by omega]⟩
  | n + 2 => by
    have ih1 := isMonicMatrixPolyDeg_chebMatrixPoly (n + 1)
    have ih0 := isMonicMatrixPolyDeg_chebMatrixPoly n
    refine ⟨by rw [chebMatrixPoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ih1.1,
      ih0.2 (n + 2) (by omega), sub_zero], fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [chebMatrixPoly, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      ih1.2 m (by omega), ih0.2 (m + 1) (by omega), sub_zero]

private lemma chebMoment_symm_and_comm (k : ℕ) :
    ∀ j, (chebJacobiStep^[k] (chebBasisVec 0) j)ᵀ = chebJacobiStep^[k] (chebBasisVec 0) j ∧
      Commute swapFinTwo (chebJacobiStep^[k] (chebBasisVec 0) j) := by
  induction k with
  | zero =>
    intro j; rcases eq_or_ne j 0 with rfl | hj
    · simp [chebBasisVec, Commute.one_right]
    · simp [chebBasisVec, hj]
  | succ k ih =>
    intro j; rw [Function.iterate_succ_apply']
    rcases j with _ | j
    · have hswap : swapFinTwoᵀ = swapFinTwo := by ext r s; simp [swapFinTwo, eq_comm]
      refine ⟨?_, ((ih 0).2.mul_right (Commute.refl swapFinTwo).neg_right).add_right (ih 1).2⟩
      dsimp only [chebJacobiStep]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg, hswap, (ih 0).1,
        (ih 1).1, mul_neg, neg_mul, (ih 0).2.eq]
    · refine ⟨?_, (ih j).2.add_right (ih (j + 2)).2⟩
      dsimp only [chebJacobiStep]; rw [Matrix.transpose_add, (ih j).1, (ih (j + 2)).1]

private lemma momentPairing_chebMatrixPoly_X_pow (n : ℕ) :
    ∀ k : ℕ, momentPairing chebyshevMatrixMoment (chebMatrixPoly n) (Polynomial.X ^ k) =
      chebJacobiStep^[k] (chebBasisVec 0) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · intro k; simpa [chebMatrixPoly, chebyshevMatrixMoment] using
        momentPairing_X_pow_X_pow chebyshevMatrixMoment 0 k
    · intro k
      have hcomm : chebyshevMatrixMoment k * (-swapFinTwo) =
          -(swapFinTwo * chebyshevMatrixMoment k) := by
        rw [mul_neg, show chebyshevMatrixMoment k = chebJacobiStep^[k] (chebBasisVec 0) 0 from rfl,
          (chebMoment_symm_and_comm k 0).2.eq]
      have h1 : momentPairing chebyshevMatrixMoment Polynomial.X (Polynomial.X ^ k) =
          chebyshevMatrixMoment (1 + k) := by
        simpa using momentPairing_X_pow_X_pow chebyshevMatrixMoment 1 k
      have h0 : momentPairing chebyshevMatrixMoment 1 (Polynomial.X ^ k) =
          chebyshevMatrixMoment k := by
        simpa using momentPairing_X_pow_X_pow chebyshevMatrixMoment 0 k
      rw [chebMatrixPoly, momentPairing_add_left, h1, momentPairing_C_left, h0, Nat.add_comm 1 k,
        show chebyshevMatrixMoment (k + 1) =
          chebJacobiStep^[k + 1] (chebBasisVec 0) 0 from rfl, Function.iterate_succ_apply']
      dsimp only [chebJacobiStep]; rw [← show chebyshevMatrixMoment k =
        chebJacobiStep^[k] (chebBasisVec 0) 0 from rfl, hcomm]; abel
    · intro k
      rw [chebMatrixPoly, momentPairing_sub_left, momentPairing_X_mul_eq, ← pow_succ,
        ih (n + 1) (by omega) (k + 1), ih n (by omega) k, Function.iterate_succ_apply']
      simp [chebJacobiStep]

private lemma chebJacobiStep_iter_triangular (k : ℕ) :
    (∀ m > k, chebJacobiStep^[k] (chebBasisVec 0) m = 0) ∧
      chebJacobiStep^[k] (chebBasisVec 0) k = 1 := by
  induction k with
  | zero => exact ⟨fun m hm ↦ by simp [chebBasisVec, Nat.ne_of_gt hm], rfl⟩
  | succ k ih =>
    refine ⟨fun m hm ↦ ?_, by rw [Function.iterate_succ_apply', chebJacobiStep, ih.2,
      ih.1 (k + 2) (by omega), add_zero]⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply', chebJacobiStep, ih.1 j (by omega), ih.1 (j + 2) (by omega),
      add_zero]

private lemma transposePoly_chebMatrixPoly :
    ∀ n : ℕ, transposePoly (chebMatrixPoly n) = chebMatrixPoly n
  | 0 => by ext k r s; rw [coeff_transposePoly, chebMatrixPoly, Polynomial.coeff_one]; split_ifs <;>
      simp [Matrix.one_apply, eq_comm]
  | 1 => by
    ext k r s; rw [coeff_transposePoly, chebMatrixPoly, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_C, Matrix.transpose_add]
    split_ifs <;> simp [Matrix.one_apply, swapFinTwo, Function.swap, eq_comm]
  | n + 2 => by
    have ih1 := transposePoly_chebMatrixPoly (n + 1)
    have ih0 := transposePoly_chebMatrixPoly n
    ext k : 2
    rw [coeff_transposePoly, chebMatrixPoly, Polynomial.coeff_sub, Matrix.transpose_sub,
      ← coeff_transposePoly (chebMatrixPoly n), ih0]; congr 1
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_X_mul, ← coeff_transposePoly, ih1]

/-- Positive benchmark: `chebyshevMatrixMoment` is a non-diagonal `2 × 2` regular moment sequence
over `ℚ`. -/
theorem isRegularMomentSeq_chebyshevMatrixMoment :
    IsRegularMomentSeq chebyshevMatrixMoment := by
  rw [isRegularMomentSeq_iff_exists_biorthogonal]
  have hL : IsLeftMonicOrthogonal chebyshevMatrixMoment chebMatrixPoly (fun _ ↦ 1) :=
    ⟨isMonicMatrixPolyDeg_chebMatrixPoly, fun _ ↦ isUnit_one,
      fun n k hkn ↦ by
        rw [momentPairing_chebMatrixPoly_X_pow, (chebJacobiStep_iter_triangular k).1 n hkn],
      fun n ↦ by rw [momentPairing_chebMatrixPoly_X_pow, (chebJacobiStep_iter_triangular n).2]⟩
  have hR : IsRightMonicOrthogonal chebyshevMatrixMoment chebMatrixPoly (fun _ ↦ 1) := by
    rw [isRightMonicOrthogonal_iff_transpose]
    simpa [show (fun k ↦ (chebyshevMatrixMoment k)ᵀ) = chebyshevMatrixMoment from
      funext fun k ↦ (chebMoment_symm_and_comm k 0).1, transposePoly_chebMatrixPoly] using hL
  exact ⟨chebMatrixPoly, chebMatrixPoly, fun _ ↦ 1,
    isBiorthogonalMatrixPolySeq_of_left_right_orthogonal hL hR⟩
end Benchmarks

end PaperLib.Matrix
