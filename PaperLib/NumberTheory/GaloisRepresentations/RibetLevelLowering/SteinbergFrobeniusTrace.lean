module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Local Steinberg--Frobenius Trace Congruences and Eigenvalue Dichotomy

Let $\bar{\rho} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(k)$ be a
two-dimensional modular Galois representation over a field $k$ of residue characteristic $\ell$,
unramified at a prime $p \nmid N(\bar{\rho})\ell$. Its local Frobenius endomorphism
$F_p : V \to_k V$ acts on a two-dimensional $k$-vector space $V$ with trace $a_p = \mathrm{tr}(F_p)$
and determinant $\det(F_p) = p \varepsilon(p)$, where $\varepsilon = u^2$ is the Nebentypus value at
$p$. When $\bar{\rho}$ simultaneously arises from a $p$-new eigenform whose local automorphic
component at $p$ is a twisted Steinberg representation of $U_p$-eigenvalue $u \in k^\times$,
local-global compatibility equips $F_p$ with a nonzero Steinberg invariant line of eigenvalue $u p$
and an unramified quotient functional of eigenvalue $u$.

Evaluating the $2 \times 2$ characteristic polynomial
$\det(X \cdot I_2 - F_p) = X^2 - a_p X + p u^2$ at $X = u p$ yields
$$u p \bigl(u(p + 1) - a_p\bigr) = 0.$$
Whenever $(p : k) \neq 0$ (i.e., $p \neq \ell$), invertibility of $u p$ in $k$ forces the exact
linear trace congruence $a_p = u(p + 1)$ and the squared Ribet--Diamond--Taylor level-raising
congruence
$$a_p^2 = \varepsilon(p)(p + 1)^2 \quad \text{in } k.$$
Taking the contrapositive yields direct local level lowering whenever
$a_p^2 \neq \varepsilon(p + 1)^2$.
At a level-raising prime where $a_p = u(p + 1)$, the characteristic polynomial factors as
$(X - u p)(X - u)$ with discriminant $u^2(p - 1)^2$, splitting into two distinct regimes:
1. **Mazur's Principle Regime** ($(p : k) \neq 1$, i.e., $p \not\equiv 1 \pmod{\ell}$): the two
   Frobenius eigenvalues $u p$ and $u$ are distinct in $k$.
2. **Ribet's Auxiliary-Prime Regime** ($(p : k) = 1$, i.e., $p \equiv 1 \pmod{\ell}$): the
   eigenvalues coalesce to $u$ with trace $2 u$, squared trace $4 \varepsilon$, and zero
   discriminant, necessitating Shimura-curve character switching.

Finally, explicit $2 \times 2$ operators over $\mathbb{F}_3$ at $p = \ell = 3$ demonstrate that both
$a_p = u(p + 1)$ and $a_p^2 = \varepsilon(p + 1)^2$ fail once the hypothesis $(p : k) \neq 0$ is
omitted.

## Main declarations

- `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.det_smul_one_sub_fin_two`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.cayley_hamilton_fin_two`,
  `eigenvalue_quadratic_eq_zero_of_basis_end`, `dual_eigenvalue_quadratic_eq_zero_of_basis_end`:
  characteristic quadratic, $2 \times 2$ Cayley--Hamilton identity, and eigenvector/dual-functional
  root theorems on rank-$2$ modules.
- `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.IsSteinbergFrobCompatible`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.IsSteinbergQuotCompatible`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.steinbergDiagEnd`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.steinbergUpperEnd`:
  Steinberg subrepresentation and quotient compatibility predicates and concrete diagonal and
  non-semisimple upper-triangular realizations.
- `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.steinberg_unramified_trace_eq`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.steinberg_unramified_trace_sq_eq`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.steinberg_quotient_trace_eq`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.not_steinberg_of_trace_sq_ne`:
  linear and squared Frobenius--Steinberg trace congruences and contrapositive level-lowering
  obstructions.
- `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.steinberg_eigenvalues_distinct_iff`,
  `NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace.steinberg_discriminant_eq_sq`,
  `steinberg_trace_congruence_fails_at_char_prime`:
  Mazur vs. Ribet eigenvalue distinctness and discriminant dichotomy, and sharpness counterexamples
  at $p = \ell = 3$.

## References

- K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. **100** (1990), 431--476, Section 5 and Theorem 1.1.
- F. Diamond and R. Taylor, *Non-optimal levels of mod $\ell$ modular representations*, Invent.
  Math. **115** (1994), 435--462, Section 2 and Theorem A.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace

/-! ### Part 1: Characteristic Quadratics and Eigenvector Roots on Rank-2 Modules -/

section MatrixQuadratic

variable {R : Type*} [CommRing R]

/-- For any $2 \times 2$ matrix $A$ over a commutative ring $R$ and any scalar $x \in R$,
$\det(x \cdot I_2 - A) = x^2 - \mathrm{tr}(A) x + \det(A)$. -/
theorem det_smul_one_sub_fin_two (A : Matrix (Fin 2) (Fin 2) R) (x : R) :
    Matrix.det (x • (1 : Matrix (Fin 2) (Fin 2) R) - A) =
      x ^ 2 - Matrix.trace A * x + Matrix.det A := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero]
  ring

/-- Explicit $2 \times 2$ Cayley--Hamilton identity:
$A^2 - \mathrm{tr}(A) \cdot A + \det(A) \cdot I_2 = 0$ over any commutative ring $R$. -/
theorem cayley_hamilton_fin_two (A : Matrix (Fin 2) (Fin 2) R) :
    A ^ 2 - Matrix.trace A • A + Matrix.det A • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  rw [sq, Matrix.det_fin_two, Matrix.trace_fin_two]
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- Over an integral domain $R$, if $v \in R^2$ is nonzero and $A v = \mu v$, then
$\det(\mu \cdot I_2 - A) = 0$. -/
theorem mulVec_eigenvector_det_sub_eq_zero [IsDomain R]
    (A : Matrix (Fin 2) (Fin 2) R) (μ : R) {v : Fin 2 → R}
    (hv : v ≠ 0) (heig : A.mulVec v = μ • v) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) R) - A) = 0 := by
  set B : Matrix (Fin 2) (Fin 2) R := μ • (1 : Matrix (Fin 2) (Fin 2) R) - A
  have hBv : B.mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hadj : (Matrix.adjugate B).mulVec (B.mulVec v) = Matrix.det B • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hBv, Matrix.mulVec_zero] at hadj
  have hsmul : Matrix.det B • v = 0 := hadj.symm
  by_contra hdet
  apply hv
  ext i
  have hi : Matrix.det B * v i = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hsmul i
  exact (mul_eq_zero.mp hi).resolve_left hdet

/-- Over an integral domain $R$, any eigenvalue $\mu$ of a $2 \times 2$ matrix $A$ with a nonzero
eigenvector $v \in R^2$ satisfies $\mu^2 - \mathrm{tr}(A)\mu + \det(A) = 0$. -/
theorem eigenvalue_quadratic_eq_zero_of_mulVec [IsDomain R]
    (A : Matrix (Fin 2) (Fin 2) R) (μ : R) {v : Fin 2 → R}
    (hv : v ≠ 0) (heig : A.mulVec v = μ • v) :
    μ ^ 2 - Matrix.trace A * μ + Matrix.det A = 0 := by
  rw [← det_smul_one_sub_fin_two A μ]
  exact mulVec_eigenvector_det_sub_eq_zero A μ hv heig

/-- Evaluating $X^2 - \mathrm{tr} \cdot X + p u^2$ at the Steinberg subrepresentation eigenvalue
$X = u p$ factors as $u p \bigl(u(p + 1) - \mathrm{tr}\bigr)$. -/
theorem steinberg_quadratic_eval_factor (p : ℕ) (u tr : R) :
    (u * (p : R)) ^ 2 - tr * (u * (p : R)) + (p : R) * u ^ 2 =
      u * (p : R) * (u * ((p + 1 : ℕ) : R) - tr) := by
  push_cast
  ring

/-- Evaluating $X^2 - \mathrm{tr} \cdot X + p u^2$ at the Steinberg unramified quotient eigenvalue
$X = u$ factors as $u \bigl(u(p + 1) - \mathrm{tr}\bigr)$. -/
theorem steinberg_quotient_quadratic_eval_factor (p : ℕ) (u tr : R) :
    u ^ 2 - tr * u + (p : R) * u ^ 2 =
      u * (u * ((p + 1 : ℕ) : R) - tr) := by
  push_cast
  ring

/-- Exact linear factorization $X^2 - u(p + 1) X + p u^2 = (X - u p)(X - u)$. -/
theorem steinberg_charpoly_factor (p : ℕ) (u x : R) :
    x ^ 2 - u * ((p + 1 : ℕ) : R) * x + (p : R) * u ^ 2 =
      (x - u * (p : R)) * (x - u) := by
  push_cast
  ring

/-- Exact Frobenius discriminant identity at a Steinberg level-raising prime:
$\bigl(u(p + 1)\bigr)^2 - 4 p u^2 = u^2 (p - 1)^2$ in any commutative ring $R$. -/
theorem steinberg_discriminant_eq_sq (p : ℕ) (u : R) :
    (u * ((p + 1 : ℕ) : R)) ^ 2 - 4 * ((p : R) * u ^ 2) =
      u ^ 2 * ((p : R) - 1) ^ 2 := by
  push_cast
  ring

end MatrixQuadratic

/-! ### Part 2: Steinberg Subrepresentation and Quotient Compatibility Predicates -/

section SteinbergCompatibilityRing

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- An unramified Frobenius endomorphism `F : M →ₗ[R] M` on a free rank-$2$ `R`-module `M` (equipped
with basis `b`) is Steinberg-compatible at prime `p` with Nebentypus `ε` and $U_p$-eigenvalue `u`
if `u ≠ 0`, `u ^ 2 = ε`, `det F = p * ε`, and `F` admits a nonzero eigenvector of eigenvalue
`u * p` spanning the Steinberg invariant line. -/
def IsSteinbergFrobCompatible
    (_b : Module.Basis (Fin 2) R M) (p : ℕ) (ε u : R) (F : M →ₗ[R] M) : Prop :=
  u ≠ 0 ∧ u ^ 2 = ε ∧ LinearMap.det F = (p : R) * ε ∧
    ∃ v : M, v ≠ 0 ∧ F v = (u * (p : R)) • v

/-- Explicit conjunction unfolding of `IsSteinbergFrobCompatible`. -/
@[simp]
theorem isSteinbergFrobCompatible_iff
    (b : Module.Basis (Fin 2) R M) (p : ℕ) (ε u : R) (F : M →ₗ[R] M) :
    IsSteinbergFrobCompatible b p ε u F ↔
      u ≠ 0 ∧ u ^ 2 = ε ∧ LinearMap.det F = (p : R) * ε ∧
        ∃ v : M, v ≠ 0 ∧ F v = (u * (p : R)) • v :=
  Iff.rfl

/-- `IsSteinbergFrobCompatible` is independent of the choice of rank-$2$ basis of `M`. -/
theorem IsSteinbergFrobCompatible.of_basis_change
    {b b' : Module.Basis (Fin 2) R M} {p : ℕ} {ε u : R} {F : M →ₗ[R] M}
    (h : IsSteinbergFrobCompatible b p ε u F) :
    IsSteinbergFrobCompatible b' p ε u F :=
  h

/-- Dual unramified quotient compatibility (`IsSteinbergQuotCompatible`): `F : M →ₗ[R] M` satisfies
`u ≠ 0`, `u ^ 2 = ε`, `det F = p * ε`, and admits a nonzero linear functional `φ : M →ₗ[R] R` with
`φ ∘ F = u • φ` modeling the one-dimensional unramified Steinberg quotient. -/
def IsSteinbergQuotCompatible
    (_b : Module.Basis (Fin 2) R M) (p : ℕ) (ε u : R) (F : M →ₗ[R] M) : Prop :=
  u ≠ 0 ∧ u ^ 2 = ε ∧ LinearMap.det F = (p : R) * ε ∧
    ∃ φ : M →ₗ[R] R, φ ≠ 0 ∧ φ.comp F = u • φ

/-- Explicit conjunction unfolding of `IsSteinbergQuotCompatible`. -/
@[simp]
theorem isSteinbergQuotCompatible_iff
    (b : Module.Basis (Fin 2) R M) (p : ℕ) (ε u : R) (F : M →ₗ[R] M) :
    IsSteinbergQuotCompatible b p ε u F ↔
      u ≠ 0 ∧ u ^ 2 = ε ∧ LinearMap.det F = (p : R) * ε ∧
        ∃ φ : M →ₗ[R] R, φ ≠ 0 ∧ φ.comp F = u • φ :=
  Iff.rfl

/-- Canonical diagonal $2 \times 2$ Steinberg--Frobenius matrix $\mathrm{diag}(u p, u)$. -/
def steinbergDiagMatrix (p : ℕ) (u : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![u * (p : R), 0], ![0, u]]

/-- Trace of `steinbergDiagMatrix p u` equals $u(p + 1)$. -/
@[scoped simp]
theorem trace_steinbergDiagMatrix (p : ℕ) (u : R) :
    Matrix.trace (steinbergDiagMatrix p u) = u * ((p + 1 : ℕ) : R) := by
  rw [steinbergDiagMatrix, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  ring

/-- Determinant of `steinbergDiagMatrix p u` equals $p u^2$. -/
@[scoped simp]
theorem det_steinbergDiagMatrix (p : ℕ) (u : R) :
    Matrix.det (steinbergDiagMatrix p u) = (p : R) * u ^ 2 := by
  rw [steinbergDiagMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Canonical diagonal Steinberg--Frobenius linear endomorphism on `Fin 2 → R`. -/
def steinbergDiagEnd (p : ℕ) (u : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  Matrix.toLin' (steinbergDiagMatrix p u)

/-- Trace of `steinbergDiagEnd p u` equals $u(p + 1)$. -/
@[scoped simp]
theorem trace_steinbergDiagEnd (p : ℕ) (u : R) :
    LinearMap.trace R (Fin 2 → R) (steinbergDiagEnd p u) = u * ((p + 1 : ℕ) : R) := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin 2)), steinbergDiagEnd]
  change Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' (steinbergDiagMatrix p u))) = _
  rw [LinearMap.toMatrix'_toLin', trace_steinbergDiagMatrix]

/-- Every nonzero $U_p$-sign $u \in R$ makes `steinbergDiagEnd p u` Steinberg-compatible at prime
$p$ with Nebentypus $\varepsilon = u^2$. -/
theorem isSteinbergFrobCompatible_steinbergDiagEnd [Nontrivial R]
    (p : ℕ) {u : R} (hu : u ≠ 0) :
    IsSteinbergFrobCompatible (Pi.basisFun R (Fin 2)) p (u ^ 2) u (steinbergDiagEnd p u) := by
  refine ⟨hu, rfl, ?_, ![1, 0], ?_, ?_⟩
  · rw [steinbergDiagEnd, LinearMap.det_toLin', det_steinbergDiagMatrix]
  · intro h0
    exact one_ne_zero (congr_fun h0 0)
  · ext i
    fin_cases i
    · simp [steinbergDiagEnd, steinbergDiagMatrix, Matrix.mulVec, dotProduct]
    · simp [steinbergDiagEnd, steinbergDiagMatrix, Matrix.mulVec, dotProduct]

/-- `steinbergDiagEnd p u` also satisfies `IsSteinbergQuotCompatible` via the second coordinate
projection $\pi_1 : R^2 \to_R R$. -/
theorem isSteinbergQuotCompatible_steinbergDiagEnd [Nontrivial R]
    (p : ℕ) {u : R} (hu : u ≠ 0) :
    IsSteinbergQuotCompatible (Pi.basisFun R (Fin 2)) p (u ^ 2) u (steinbergDiagEnd p u) := by
  refine ⟨hu, rfl, ?_, LinearMap.proj 1, ?_, ?_⟩
  · rw [steinbergDiagEnd, LinearMap.det_toLin', det_steinbergDiagMatrix]
  · intro h0
    have h10 : (LinearMap.proj 1 : (Fin 2 → R) →ₗ[R] R) ![0, 1] = 0 := by
      rw [h0]
      rfl
    exact one_ne_zero h10
  · ext v
    simp [steinbergDiagEnd, steinbergDiagMatrix, Matrix.mulVec, dotProduct]

/-- Upper-triangular Steinberg--Frobenius matrix $\begin{pmatrix} u p & c \\ 0 & u \end{pmatrix}$
incorporating a nontrivial extension parameter $c \in R$. -/
def steinbergUpperMatrix (p : ℕ) (u c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![u * (p : R), c], ![0, u]]

/-- Trace of `steinbergUpperMatrix p u c` equals $u(p + 1)$ independently of $c$. -/
@[scoped simp]
theorem trace_steinbergUpperMatrix (p : ℕ) (u c : R) :
    Matrix.trace (steinbergUpperMatrix p u c) = u * ((p + 1 : ℕ) : R) := by
  rw [steinbergUpperMatrix, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  ring

/-- Determinant of `steinbergUpperMatrix p u c` equals $p u^2$ independently of $c$. -/
@[scoped simp]
theorem det_steinbergUpperMatrix (p : ℕ) (u c : R) :
    Matrix.det (steinbergUpperMatrix p u c) = (p : R) * u ^ 2 := by
  rw [steinbergUpperMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Upper-triangular Steinberg--Frobenius linear endomorphism on `Fin 2 → R`. -/
def steinbergUpperEnd (p : ℕ) (u c : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  Matrix.toLin' (steinbergUpperMatrix p u c)

/-- Trace of `steinbergUpperEnd p u c` equals $u(p + 1)$. -/
@[scoped simp]
theorem trace_steinbergUpperEnd (p : ℕ) (u c : R) :
    LinearMap.trace R (Fin 2 → R) (steinbergUpperEnd p u c) = u * ((p + 1 : ℕ) : R) := by
  rw [LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin 2)), steinbergUpperEnd]
  change Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' (steinbergUpperMatrix p u c))) = _
  rw [LinearMap.toMatrix'_toLin', trace_steinbergUpperMatrix]

/-- Every nonzero $u \in R$ makes `steinbergUpperEnd p u c` Steinberg-compatible at prime $p$. -/
theorem isSteinbergFrobCompatible_steinbergUpperEnd [Nontrivial R]
    (p : ℕ) {u : R} (hu : u ≠ 0) (c : R) :
    IsSteinbergFrobCompatible (Pi.basisFun R (Fin 2)) p (u ^ 2) u (steinbergUpperEnd p u c) := by
  refine ⟨hu, rfl, ?_, ![1, 0], ?_, ?_⟩
  · rw [steinbergUpperEnd, LinearMap.det_toLin', det_steinbergUpperMatrix]
  · intro h0
    exact one_ne_zero (congr_fun h0 0)
  · ext i
    fin_cases i
    · simp [steinbergUpperEnd, steinbergUpperMatrix, Matrix.mulVec, dotProduct]
    · simp [steinbergUpperEnd, steinbergUpperMatrix, Matrix.mulVec, dotProduct]

/-- Every nonzero $u \in R$ also makes `steinbergUpperEnd p u c` quotient-compatible via the second
coordinate projection $\pi_1 : R^2 \to_R R$. -/
theorem isSteinbergQuotCompatible_steinbergUpperEnd [Nontrivial R]
    (p : ℕ) {u : R} (hu : u ≠ 0) (c : R) :
    IsSteinbergQuotCompatible (Pi.basisFun R (Fin 2)) p (u ^ 2) u (steinbergUpperEnd p u c) := by
  refine ⟨hu, rfl, ?_, LinearMap.proj 1, ?_, ?_⟩
  · rw [steinbergUpperEnd, LinearMap.det_toLin', det_steinbergUpperMatrix]
  · intro h0
    have h10 : (LinearMap.proj 1 : (Fin 2 → R) →ₗ[R] R) ![0, 1] = 0 := by
      rw [h0]
      rfl
    exact one_ne_zero h10
  · ext v
    simp [steinbergUpperEnd, steinbergUpperMatrix, Matrix.mulVec, dotProduct]

/-- Non-diagonality witness: `steinbergUpperEnd p u c ≠ steinbergDiagEnd p u` when $c \neq 0$. -/
theorem steinbergUpperEnd_ne_steinbergDiagEnd
    (p : ℕ) (u : R) {c : R} (hc : c ≠ 0) :
    steinbergUpperEnd p u c ≠ steinbergDiagEnd p u := by
  intro heq
  apply hc
  have hval := congr_fun (LinearMap.congr_fun heq ![0, 1]) 0
  simpa [steinbergUpperEnd, steinbergDiagEnd, steinbergUpperMatrix, steinbergDiagMatrix,
    Matrix.mulVec, dotProduct] using hval

/-- Conjugation / equivariant isomorphism invariance of `IsSteinbergFrobCompatible`: transporting
an endomorphism `F` along any $R$-linear equivalence `e : M ≃ₗ[R] M'` preserves Steinberg
compatibility. -/
theorem IsSteinbergFrobCompatible.conj_linearEquiv
    {M' : Type*} [AddCommGroup M'] [Module R M']
    {b : Module.Basis (Fin 2) R M} (b' : Module.Basis (Fin 2) R M')
    (e : M ≃ₗ[R] M') {p : ℕ} {ε u : R} {F : M →ₗ[R] M}
    (h : IsSteinbergFrobCompatible b p ε u F) :
    IsSteinbergFrobCompatible b' p ε u (e.conj F) := by
  rcases h with ⟨hu, hu2, hdet, v, hv, heig⟩
  refine ⟨hu, hu2, ?_, e v, ?_, ?_⟩
  · rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, hdet]
  · intro he0
    exact hv (e.injective (he0.trans e.map_zero.symm))
  · rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply, heig, map_smul]

/-- Quadratic twist / Atkin--Lehner sign negation: twisting `F` by `-1` negates the $U_p$-sign $u$
while preserving the Nebentypus $\varepsilon = u^2$. -/
theorem IsSteinbergFrobCompatible.neg_end
    {b : Module.Basis (Fin 2) R M} {p : ℕ} {ε u : R} {F : M →ₗ[R] M}
    (h : IsSteinbergFrobCompatible b p ε u F) :
    IsSteinbergFrobCompatible b p ε (-u) (-F) := by
  rcases h with ⟨hu, hu2, hdet, v, hv, heig⟩
  refine ⟨neg_ne_zero.mpr hu, ?_, ?_, v, hv, ?_⟩
  · rw [neg_sq, hu2]
  · rw [← LinearMap.det_toMatrix b, map_neg, Matrix.det_neg, Fintype.card_fin,
      even_two.neg_one_pow, one_mul, LinearMap.det_toMatrix b, hdet]
  · rw [LinearMap.neg_apply, heig, neg_mul, neg_smul]

/-- Dual Atkin--Lehner sign negation on `IsSteinbergQuotCompatible`: negating `F` negates `u` while
preserving $\varepsilon = u^2$. -/
theorem IsSteinbergQuotCompatible.neg_end
    {b : Module.Basis (Fin 2) R M} {p : ℕ} {ε u : R} {F : M →ₗ[R] M}
    (h : IsSteinbergQuotCompatible b p ε u F) :
    IsSteinbergQuotCompatible b p ε (-u) (-F) := by
  rcases h with ⟨hu, hu2, hdet, φ, hφ, heig⟩
  refine ⟨neg_ne_zero.mpr hu, ?_, ?_, φ, hφ, ?_⟩
  · rw [neg_sq, hu2]
  · rw [← LinearMap.det_toMatrix b, map_neg, Matrix.det_neg, Fintype.card_fin,
      even_two.neg_one_pow, one_mul, LinearMap.det_toMatrix b, hdet]
  · ext x
    have hx := LinearMap.congr_fun heig x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, LinearMap.smul_apply,
      smul_eq_mul] at hx ⊢
    rw [hx, neg_mul]

end SteinbergCompatibilityRing

/-! ### Part 3: Necessary Trace Congruences, Contrapositive Obstruction, and Dichotomy -/

section FrobeniusSteinbergField

variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- On a two-dimensional $k$-vector space $V$ equipped with a basis $b : \mathrm{Fin}\,2 \to V$,
every eigenvalue $\mu \in k$ of $F : V \to_k V$ admitting a nonzero eigenvector $v \in V$ satisfies
$\mu^2 - \mathrm{tr}(F)\mu + \det(F) = 0$. -/
theorem eigenvalue_quadratic_eq_zero_of_basis_end
    (b : Module.Basis (Fin 2) k V) (F : V →ₗ[k] V) (μ : k)
    {v : V} (hv : v ≠ 0) (heig : F v = μ • v) :
    μ ^ 2 - LinearMap.trace k V F * μ + LinearMap.det F = 0 := by
  set A : Matrix (Fin 2) (Fin 2) k := LinearMap.toMatrix b b F
  have hw : (b.repr v : Fin 2 → k) ≠ 0 := by
    intro hzero
    apply hv
    apply b.repr.injective
    rw [map_zero]
    ext i
    exact congr_fun hzero i
  have hAw : A.mulVec (b.repr v) = μ • (b.repr v) := by
    have hmul : A.mulVec (b.repr v) = b.repr (F v) := by
      simpa [A] using LinearMap.toMatrix_mulVec_repr b b F v
    rw [hmul, heig, map_smul]
    rfl
  have hquad : μ ^ 2 - Matrix.trace A * μ + Matrix.det A = 0 :=
    eigenvalue_quadratic_eq_zero_of_mulVec A μ hw hAw
  have htr : Matrix.trace A = LinearMap.trace k V F :=
    (LinearMap.trace_eq_matrix_trace k b F).symm
  have hdet : Matrix.det A = LinearMap.det F :=
    LinearMap.det_toMatrix b F
  rwa [htr, hdet] at hquad

/-- Dual quotient-eigenvalue counterpart: if a nonzero $k$-linear functional $\varphi : V \to_k k$
satisfies $\varphi \circ F = \mu \cdot \varphi$ on a two-dimensional $k$-vector space $V$ with basis
$b : \mathrm{Fin}\,2 \to V$, then $\mu^2 - \mathrm{tr}(F)\mu + \det(F) = 0$. -/
theorem dual_eigenvalue_quadratic_eq_zero_of_basis_end
    (b : Module.Basis (Fin 2) k V) (F : V →ₗ[k] V) (μ : k)
    {φ : V →ₗ[k] k} (hφ : φ ≠ 0) (heig : φ.comp F = μ • φ) :
    μ ^ 2 - LinearMap.trace k V F * μ + LinearMap.det F = 0 := by
  set A : Matrix (Fin 2) (Fin 2) k := LinearMap.toMatrix b b F
  set w : Fin 2 → k := fun i ↦ φ (b i)
  have hw : w ≠ 0 := by
    intro hw0
    apply hφ
    apply b.ext
    intro i
    simpa [w] using congr_fun hw0 i
  have hATw : Aᵀ.mulVec w = μ • w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, w, A]
    have hcomp : φ (F (b i)) = μ * φ (b i) := by
      simpa [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] using
        LinearMap.congr_fun heig (b i)
    rw [← hcomp]
    conv_rhs => rw [← b.sum_repr (F (b i))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, LinearMap.toMatrix_apply]
  have hquad : μ ^ 2 - Matrix.trace Aᵀ * μ + Matrix.det Aᵀ = 0 :=
    eigenvalue_quadratic_eq_zero_of_mulVec Aᵀ μ hw hATw
  rw [Matrix.trace_transpose, Matrix.det_transpose] at hquad
  have htr : Matrix.trace A = LinearMap.trace k V F :=
    (LinearMap.trace_eq_matrix_trace k b F).symm
  have hdet : Matrix.det A = LinearMap.det F :=
    LinearMap.det_toMatrix b F
  rwa [htr, hdet] at hquad

/-- Over a field $k$, when $u \neq 0$ and $(p : k) \neq 0$, the Steinberg line eigenvalue $u p$ is a
root of $X^2 - \mathrm{tr} \cdot X + p u^2$ if and only if $\mathrm{tr} = u(p + 1)$. -/
theorem steinberg_root_eq_zero_iff_trace_eq
    {p : ℕ} {u tr : k} (hu : u ≠ 0) (hp : (p : k) ≠ 0) :
    (u * (p : k)) ^ 2 - tr * (u * (p : k)) + (p : k) * u ^ 2 = 0 ↔
      tr = u * ((p + 1 : ℕ) : k) := by
  rw [steinberg_quadratic_eval_factor]
  have hup : u * (p : k) ≠ 0 := mul_ne_zero hu hp
  rw [mul_eq_zero]
  constructor
  · rintro (hbad | hsub)
    · exact False.elim (hup hbad)
    · exact (sub_eq_zero.mp hsub).symm
  · intro htr
    right
    rw [htr, sub_self]

/-- Over a field $k$, when $u \neq 0$, the Steinberg quotient eigenvalue $u$ is a root of
$X^2 - \mathrm{tr} \cdot X + p u^2$ if and only if $\mathrm{tr} = u(p + 1)$. -/
theorem steinberg_quotient_root_eq_zero_iff_trace_eq
    {p : ℕ} {u tr : k} (hu : u ≠ 0) :
    u ^ 2 - tr * u + (p : k) * u ^ 2 = 0 ↔
      tr = u * ((p + 1 : ℕ) : k) := by
  rw [steinberg_quotient_quadratic_eval_factor, mul_eq_zero]
  constructor
  · rintro (hbad | hsub)
    · exact False.elim (hu hbad)
    · exact (sub_eq_zero.mp hsub).symm
  · intro htr
    right
    rw [htr, sub_self]

/-- **Linear Steinberg--Frobenius Trace Theorem (`steinberg_unramified_trace_eq`)**: if
`F : V →ₗ[k] V` on a two-dimensional `k`-vector space `V` is Steinberg-compatible at prime `p` with
Nebentypus `ε` and $U_p$-sign `u`, and `(p : k) ≠ 0` ($p \neq \ell$), then
$\mathrm{tr}(F) = u(p + 1)$. -/
theorem steinberg_unramified_trace_eq
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {ε u : k} {F : V →ₗ[k] V}
    (hp : (p : k) ≠ 0) (hSt : IsSteinbergFrobCompatible b p ε u F) :
    LinearMap.trace k V F = u * ((p + 1 : ℕ) : k) := by
  rcases hSt with ⟨hu, hu2, hdet, v, hv, heig⟩
  have hquad :
      (u * (p : k)) ^ 2 - LinearMap.trace k V F * (u * (p : k)) + LinearMap.det F = 0 :=
    eigenvalue_quadratic_eq_zero_of_basis_end b F (u * (p : k)) hv heig
  rw [hdet, ← hu2] at hquad
  exact (steinberg_root_eq_zero_iff_trace_eq hu hp).mp hquad

/-- **Squared Steinberg--Frobenius Congruence (`steinberg_unramified_trace_sq_eq`)**: if an
unramified two-dimensional Frobenius endomorphism `F : V →ₗ[k] V` is Steinberg-compatible at prime
`p` with Nebentypus `ε` and $U_p$-sign `u`, and `(p : k) ≠ 0` ($p \neq \ell$), then
$$\mathrm{tr}(F)^2 = \varepsilon \cdot (p + 1)^2 \quad \text{in } k.$$ -/
theorem steinberg_unramified_trace_sq_eq
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {ε u : k} {F : V →ₗ[k] V}
    (hp : (p : k) ≠ 0) (hSt : IsSteinbergFrobCompatible b p ε u F) :
    LinearMap.trace k V F ^ 2 = ε * ((p + 1 : ℕ) : k) ^ 2 := by
  have htr : LinearMap.trace k V F = u * ((p + 1 : ℕ) : k) :=
    steinberg_unramified_trace_eq b hp hSt
  rcases hSt with ⟨_, hu2, _, _⟩
  rw [htr, mul_pow, hu2]

/-- **Quotient Steinberg--Frobenius Trace Theorem (`steinberg_quotient_trace_eq`)**: if
`F : V →ₗ[k] V` satisfies dual quotient compatibility `IsSteinbergQuotCompatible b p ε u F`, then
$\mathrm{tr}(F) = u(p + 1)$ and $\mathrm{tr}(F)^2 = \varepsilon(p + 1)^2$ hold unconditionally
(even without $(p : k) \neq 0$, because $u \in k^\times$). -/
theorem steinberg_quotient_trace_eq
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {ε u : k} {F : V →ₗ[k] V}
    (hQt : IsSteinbergQuotCompatible b p ε u F) :
    LinearMap.trace k V F = u * ((p + 1 : ℕ) : k) ∧
      LinearMap.trace k V F ^ 2 = ε * ((p + 1 : ℕ) : k) ^ 2 := by
  rcases hQt with ⟨hu, hu2, hdet, φ, hφ, heig⟩
  have hquad : u ^ 2 - LinearMap.trace k V F * u + LinearMap.det F = 0 :=
    dual_eigenvalue_quadratic_eq_zero_of_basis_end b F u hφ heig
  rw [hdet, ← hu2] at hquad
  have htr : LinearMap.trace k V F = u * ((p + 1 : ℕ) : k) :=
    (steinberg_quotient_root_eq_zero_iff_trace_eq hu).mp hquad
  refine ⟨htr, ?_⟩
  rw [htr, mul_pow, hu2]

/-- Unique recovery of the $U_p$-eigenvalue $u$ from the Frobenius trace whenever
$((p + 1 : \mathbb{N}) : k) \neq 0$: if `IsSteinbergFrobCompatible b p ε u₁ F` and
`IsSteinbergFrobCompatible b p ε u₂ F` with `(p : k) ≠ 0`, then $u_1 = u_2$. -/
theorem steinberg_sign_unique_of_add_one_ne_zero
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {ε u₁ u₂ : k} {F : V →ₗ[k] V}
    (hp : (p : k) ≠ 0) (hp1 : ((p + 1 : ℕ) : k) ≠ 0)
    (h₁ : IsSteinbergFrobCompatible b p ε u₁ F)
    (h₂ : IsSteinbergFrobCompatible b p ε u₂ F) :
    u₁ = u₂ := by
  have htr₁ : LinearMap.trace k V F = u₁ * ((p + 1 : ℕ) : k) :=
    steinberg_unramified_trace_eq b hp h₁
  have htr₂ : LinearMap.trace k V F = u₂ * ((p + 1 : ℕ) : k) :=
    steinberg_unramified_trace_eq b hp h₂
  exact mul_right_cancel₀ hp1 (htr₁.symm.trans htr₂)

/-- Trivial-Nebentypus sign dichotomy: when $u^2 = 1$ in $k$ and $(p : k) \neq 0$, any endomorphism
$F : V \to_k V$ with $\det(F) = p$ and nonzero eigenvector $v$ of eigenvalue $u p$ satisfies either
$u = 1$ and $\mathrm{tr}(F) = p + 1$, or $u = -1$ and $\mathrm{tr}(F) = -(p + 1)$. -/
theorem steinberg_trivial_nebentypus_trace_dichotomy
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {u : k} {F : V →ₗ[k] V}
    (hp : (p : k) ≠ 0) (hu2 : u ^ 2 = 1) (hdet : LinearMap.det F = (p : k))
    (heig : ∃ v : V, v ≠ 0 ∧ F v = (u * (p : k)) • v) :
    (u = 1 ∧ LinearMap.trace k V F = ((p + 1 : ℕ) : k)) ∨
      (u = -1 ∧ LinearMap.trace k V F = -((p + 1 : ℕ) : k)) := by
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hu2
    exact zero_ne_one hu2
  have hSt : IsSteinbergFrobCompatible b p 1 u F := by
    refine ⟨hu0, hu2, ?_, heig⟩
    rw [mul_one]
    exact hdet
  have htr : LinearMap.trace k V F = u * ((p + 1 : ℕ) : k) :=
    steinberg_unramified_trace_eq b hp hSt
  rcases sq_eq_one_iff.mp hu2 with rfl | rfl
  · left
    rw [one_mul] at htr
    exact ⟨rfl, htr⟩
  · right
    rw [neg_one_mul] at htr
    exact ⟨rfl, htr⟩

/-- Trivial-Nebentypus Ribet congruence: when $u^2 = 1$, $(p : k) \neq 0$, $\det(F) = p$, and $F$
admits a nonzero eigenvector of eigenvalue $u p$, one has $\mathrm{tr}(F)^2 = (p + 1)^2$ in $k$. -/
theorem steinberg_trivial_nebentypus_trace_sq_eq
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {u : k} {F : V →ₗ[k] V}
    (hp : (p : k) ≠ 0) (hu2 : u ^ 2 = 1) (hdet : LinearMap.det F = (p : k))
    (heig : ∃ v : V, v ≠ 0 ∧ F v = (u * (p : k)) • v) :
    LinearMap.trace k V F ^ 2 = ((p + 1 : ℕ) : k) ^ 2 := by
  rcases steinberg_trivial_nebentypus_trace_dichotomy b hp hu2 hdet heig with
    ⟨_, hpos⟩ | ⟨_, hneg⟩
  · rw [hpos]
  · rw [hneg, neg_sq]

/-- **Contrapositive Direct Level-Lowering Obstruction (`not_steinberg_of_trace_sq_ne`)**: whenever
$(p : k) \neq 0$ and $\mathrm{tr}(F)^2 \neq \varepsilon (p + 1)^2$ in $k$, no $U_p$-sign $u \in k$
can make $F$ Steinberg-compatible at prime $p$ with Nebentypus $\varepsilon$. -/
theorem not_steinberg_of_trace_sq_ne
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {ε : k} (u : k) {F : V →ₗ[k] V}
    (hp : (p : k) ≠ 0)
    (htr_ne : LinearMap.trace k V F ^ 2 ≠ ε * ((p + 1 : ℕ) : k) ^ 2) :
    ¬ IsSteinbergFrobCompatible b p ε u F := by
  intro hSt
  exact htr_ne (steinberg_unramified_trace_sq_eq b hp hSt)

/-- Quotient contrapositive obstruction: whenever $\mathrm{tr}(F)^2 \neq \varepsilon (p + 1)^2$, no
$u \in k$ can make $F$ quotient-compatible (`IsSteinbergQuotCompatible b p ε u F`). -/
theorem not_steinberg_quotient_of_trace_sq_ne
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {ε : k} (u : k) {F : V →ₗ[k] V}
    (htr_ne : LinearMap.trace k V F ^ 2 ≠ ε * ((p + 1 : ℕ) : k) ^ 2) :
    ¬ IsSteinbergQuotCompatible b p ε u F := by
  intro hQt
  exact htr_ne (steinberg_quotient_trace_eq b hQt).2

/-- Trivial-Nebentypus contrapositive obstruction: if $(p : k) \neq 0$ and
$\mathrm{tr}(F)^2 \neq (p + 1)^2$, then $F$ cannot simultaneously have $\det(F) = p$ and admit a
nonzero eigenvector of eigenvalue $u p$ for any $u \in k$ with $u^2 = 1$. -/
theorem not_steinberg_trivial_nebentypus_of_trace_sq_ne
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {u : k} {F : V →ₗ[k] V}
    (hp : (p : k) ≠ 0) (hu2 : u ^ 2 = 1) (hdet : LinearMap.det F = (p : k))
    (htr_ne : LinearMap.trace k V F ^ 2 ≠ ((p + 1 : ℕ) : k) ^ 2) :
    ¬ ∃ v : V, v ≠ 0 ∧ F v = (u * (p : k)) • v := by
  intro heig
  exact htr_ne (steinberg_trivial_nebentypus_trace_sq_eq b hp hu2 hdet heig)

/-- **Eigenvalue Distinctness Dichotomy (`steinberg_eigenvalues_distinct_iff`)**: for $u \neq 0$ in
$k$, the two Steinberg Frobenius roots $u p$ and $u$ of $(X - u p)(X - u)$ are distinct in $k$ if
and only if $(p : k) \neq 1$ ($p \not\equiv 1 \pmod{\ell}$: Mazur's Principle regime vs. Ribet's
$p \equiv 1 \pmod{\ell}$ auxiliary-prime regime). -/
theorem steinberg_eigenvalues_distinct_iff
    {p : ℕ} {u : k} (hu : u ≠ 0) :
    u * (p : k) ≠ u ↔ (p : k) ≠ 1 := by
  constructor
  · intro hne hp1
    apply hne
    rw [hp1, mul_one]
  · intro hp1 heq
    apply hp1
    apply mul_left_cancel₀ hu
    rw [heq, mul_one]

/-- Frobenius discriminant nonvanishing dichotomy: for $u \neq 0$ in $k$, the Steinberg Frobenius
discriminant $u^2(p - 1)^2$ is nonzero if and only if $(p : k) \neq 1$. -/
theorem steinberg_discriminant_ne_zero_iff
    {p : ℕ} {u : k} (hu : u ≠ 0) :
    (u * ((p + 1 : ℕ) : k)) ^ 2 - 4 * ((p : k) * u ^ 2) ≠ 0 ↔ (p : k) ≠ 1 := by
  rw [steinberg_discriminant_eq_sq]
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  constructor
  · intro hne hp1
    apply hne
    rw [hp1, sub_self, zero_pow two_ne_zero, mul_zero]
  · intro hp1
    exact mul_ne_zero hu2 (pow_ne_zero 2 (sub_ne_zero.mpr hp1))

/-- In Ribet's degenerate regime $(p : k) = 1$ ($p \equiv 1 \pmod{\ell}$), the Steinberg trace
$u(p + 1)$ reduces to $2 u$ and its square reduces to $4 \varepsilon$. -/
theorem steinberg_trace_eq_two_mul_of_cast_eq_one
    (b : Module.Basis (Fin 2) k V) {p : ℕ} {ε u : k} {F : V →ₗ[k] V}
    (hp1 : (p : k) = 1) (hSt : IsSteinbergFrobCompatible b p ε u F) :
    LinearMap.trace k V F = 2 * u ∧ LinearMap.trace k V F ^ 2 = 4 * ε := by
  have hp0 : (p : k) ≠ 0 := by
    rw [hp1]
    exact one_ne_zero
  have htr : LinearMap.trace k V F = u * ((p + 1 : ℕ) : k) :=
    steinberg_unramified_trace_eq b hp0 hSt
  rcases hSt with ⟨_, hu2, _, _⟩
  have htr2 : LinearMap.trace k V F = 2 * u := by
    rw [htr]
    push_cast
    rw [hp1]
    ring
  refine ⟨htr2, ?_⟩
  rw [htr2]
  linear_combination 4 * hu2

end FrobeniusSteinbergField

/-! ### Part 4: Sharpness Counterexamples at Residue Characteristic $p = \ell$ -/

section CharacteristicSharpness

/-- Explicit nilpotent $2 \times 2$ matrix $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ over
`ZMod 3` witnessing failure of both the linear and squared Steinberg trace congruences at the
residue characteristic $p = \ell = 3$ where $(p : \mathrm{ZMod}\,3) = 0$. -/
def nilpotentMod3Matrix : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Linear endomorphism on `Fin 2 → ZMod 3` associated to `nilpotentMod3Matrix`. -/
def nilpotentMod3End : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
  Matrix.toLin' nilpotentMod3Matrix

/-- `nilpotentMod3End` satisfies `IsSteinbergFrobCompatible` at $p = 3$, $\varepsilon = 1$, $u = 1$
over `ZMod 3`. -/
theorem isSteinbergFrobCompatible_nilpotentMod3End :
    IsSteinbergFrobCompatible (Pi.basisFun (ZMod 3) (Fin 2)) 3 1 1 nilpotentMod3End := by
  refine ⟨one_ne_zero, one_pow 2, ?_, ![1, 0], ?_, ?_⟩
  · rw [nilpotentMod3End, LinearMap.det_toLin', nilpotentMod3Matrix, Matrix.det_fin_two]
    decide
  · intro h0
    exact one_ne_zero (congr_fun h0 0)
  · ext i
    fin_cases i
    · decide
    · decide

/-- Trace of `nilpotentMod3End` equals $0$ in `ZMod 3`. -/
@[scoped simp]
theorem trace_nilpotentMod3End :
    LinearMap.trace (ZMod 3) (Fin 2 → ZMod 3) nilpotentMod3End = 0 := by
  rw [LinearMap.trace_eq_matrix_trace (ZMod 3) (Pi.basisFun (ZMod 3) (Fin 2)), nilpotentMod3End]
  change Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' nilpotentMod3Matrix)) = 0
  rw [LinearMap.toMatrix'_toLin', nilpotentMod3Matrix, Matrix.trace_fin_two]
  decide

/-- Semisimple diagonal $2 \times 2$ matrix $\mathrm{diag}(0, 2)$ over `ZMod 3`, whose trace
$\mathrm{tr}(F) = 2$ satisfies $\mathrm{tr}(F)^2 = 1 = (3 + 1)^2$ yet violates the signed linear
congruence $\mathrm{tr}(F) = 1 \cdot (3 + 1)$ for $u = 1$ at $p = \ell = 3$. -/
def semisimpleMod3Matrix : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of ![![0, 0], ![0, 2]]

/-- Linear endomorphism on `Fin 2 → ZMod 3` associated to `semisimpleMod3Matrix`. -/
def semisimpleMod3End : (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
  Matrix.toLin' semisimpleMod3Matrix

/-- `semisimpleMod3End` satisfies `IsSteinbergFrobCompatible` at $p = 3$, $\varepsilon = 1$, $u = 1$
over `ZMod 3`, yet has trace $2 \neq 1 = 1 \cdot (3 + 1)$. -/
theorem semisimpleMod3End_violates_linear_trace_eq :
    IsSteinbergFrobCompatible (Pi.basisFun (ZMod 3) (Fin 2)) 3 1 1 semisimpleMod3End ∧
      LinearMap.trace (ZMod 3) (Fin 2 → ZMod 3) semisimpleMod3End = 2 ∧
      LinearMap.trace (ZMod 3) (Fin 2 → ZMod 3) semisimpleMod3End ≠
        (1 : ZMod 3) * ((3 + 1 : ℕ) : ZMod 3) := by
  have htr : LinearMap.trace (ZMod 3) (Fin 2 → ZMod 3) semisimpleMod3End = 2 := by
    rw [LinearMap.trace_eq_matrix_trace (ZMod 3) (Pi.basisFun (ZMod 3) (Fin 2)), semisimpleMod3End]
    change Matrix.trace (LinearMap.toMatrix' (Matrix.toLin' semisimpleMod3Matrix)) = 2
    rw [LinearMap.toMatrix'_toLin', semisimpleMod3Matrix, Matrix.trace_fin_two]
    decide
  refine ⟨⟨one_ne_zero, one_pow 2, ?_, ![1, 0], ?_, ?_⟩, htr, ?_⟩
  · rw [semisimpleMod3End, LinearMap.det_toLin', semisimpleMod3Matrix, Matrix.det_fin_two]
    decide
  · intro h0
    exact one_ne_zero (congr_fun h0 0)
  · ext i
    fin_cases i
    · decide
    · decide
  · rw [htr]
    decide

/-- **Sharpness Counterexample at $p = \ell$ (`steinberg_trace_congruence_fails_at_char_prime`)**:
over `k = ZMod 3` at $p = \ell = 3$ (so `(3 : ZMod 3) = 0`), `nilpotentMod3End` is nonzero and
satisfies `IsSteinbergFrobCompatible` at $p = 3$, $\varepsilon = 1$, $u = 1$, yet
$\mathrm{tr}(F) = 0 \neq 1 = 1 \cdot (3 + 1)$ and $\mathrm{tr}(F)^2 = 0 \neq 1 = (3 + 1)^2$ in
`ZMod 3` (nor does `nilpotentMod3End` satisfy `IsSteinbergQuotCompatible`!). Thus $(p : k) \neq 0$
($p \neq \ell$) is strictly indispensable in `steinberg_unramified_trace_eq` and
`steinberg_unramified_trace_sq_eq`. -/
theorem steinberg_trace_congruence_fails_at_char_prime :
    IsSteinbergFrobCompatible (Pi.basisFun (ZMod 3) (Fin 2)) 3 1 1 nilpotentMod3End ∧
      nilpotentMod3End ≠ 0 ∧
      LinearMap.trace (ZMod 3) (Fin 2 → ZMod 3) nilpotentMod3End ≠
        (1 : ZMod 3) * ((3 + 1 : ℕ) : ZMod 3) ∧
      LinearMap.trace (ZMod 3) (Fin 2 → ZMod 3) nilpotentMod3End ^ 2 ≠
        (1 : ZMod 3) * ((3 + 1 : ℕ) : ZMod 3) ^ 2 := by
  refine ⟨isSteinbergFrobCompatible_nilpotentMod3End, ?_, ?_, ?_⟩
  · intro hzero
    have hval : nilpotentMod3End ![0, 1] 0 = 0 := by
      rw [hzero]
      rfl
    revert hval
    decide
  · rw [trace_nilpotentMod3End]
    decide
  · rw [trace_nilpotentMod3End]
    decide

end CharacteristicSharpness

end NumberTheory.GaloisRepresentations.SteinbergFrobeniusTrace
