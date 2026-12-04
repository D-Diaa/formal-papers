module

public import PaperLib.RepresentationTheory.SU2.ClebschGordan
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The Clebsch–Gordan $\mathrm{GL}_2$-Invariant Determinant Polynomial

This module formalizes the classical Clebsch–Gordan determinant polynomial
$\mathrm{Det}^{\mathbf{r}}$ for triples of non-negative integers $(r_1, r_2, r_3)$ over an
arbitrary commutative ring $R$, realized directly in the six-variable polynomial ring
$R[X_0, Y_0, X_1, Y_1, X_2, Y_2]$ modeled as `MvPolynomial (Fin 3 × Fin 2) R`.

## Main declarations

* `TauCeti.pairBracket`: the $2 \times 2$ determinant bracket $X_i Y_j - Y_i X_j$ on pairs of
  variables, with antisymmetry (`TauCeti.pairBracket_swap`), self-vanishing
  (`TauCeti.pairBracket_self`), base-change functoriality (`TauCeti.map_pairBracket`), and total
  degree-$2$ homogeneity (`TauCeti.isHomogeneous_pairBracket`).
* `TauCeti.binaryTripleMatrixAct`: the $R$-algebra endomorphism of `MvPolynomial (Fin 3 × Fin 2) R`
  induced by $g \in M_2(R)$ via $X_{(i, j)} \mapsto g_{0 j} X_{(i, 0)} + g_{1 j} X_{(i, 1)}$,
  satisfying `TauCeti.binaryTripleMatrixAct_one`, `TauCeti.binaryTripleMatrixAct_mul`, and the
  bracket semi-invariance law `TauCeti.binaryTripleMatrixAct_pairBracket`.
* `TauCeti.scaleFactorAct`: the $R$-algebra endomorphism scaling the $k$-th variable pair
  $(X_k, Y_k)$ by $t \in R$, with multiplicative composition (`TauCeti.scaleFactorAct_mul`) and
  bracket scaling (`TauCeti.scaleFactorAct_pairBracket`).
* `TauCeti.clebschGordanDet`: the Clebsch–Gordan determinant polynomial
  $[0, 1]^{(r_1 + r_2 + r_3)/2 - r_3} [1, 2]^{(r_1 + r_2 + r_3)/2 - r_1}
  [2, 0]^{(r_1 + r_2 + r_3)/2 - r_2}$, with low-degree specializations
  (`TauCeti.clebschGordanDet_zero`, `TauCeti.clebschGordanDet_one_one_two`,
  `TauCeti.clebschGordanDet_two_two_two`) and base change (`TauCeti.map_clebschGordanDet`).
* `TauCeti.binaryTripleMatrixAct_clebschGordanDet`,
  `TauCeti.binaryTripleMatrixAct_gl_clebschGordanDet`,
  `TauCeti.binaryTripleMatrixAct_sl_clebschGordanDet`: $\mathrm{GL}_2(R)$ semi-invariance with
  weight $\det(g)^{(r_1 + r_2 + r_3)/2}$ for admissible Clebsch–Gordan triples and unconditional
  $\mathrm{SL}_2(R)$ invariance.
* `TauCeti.scaleFactorAct_zero_clebschGordanDet`, `TauCeti.scaleFactorAct_one_clebschGordanDet`,
  `TauCeti.scaleFactorAct_two_clebschGordanDet`, `TauCeti.scaleFactorAct_clebschGordanDet`,
  `TauCeti.isHomogeneous_clebschGordanDet`: per-component homogeneity of degrees $(r_1, r_2, r_3)$
  and total homogeneity of degree $r_1 + r_2 + r_3$ for admissible triples.
* `TauCeti.clebschGordanDet_ne_zero` and integral witnesses (`TauCeti.clebschGordanDet_zero_int`,
  `TauCeti.clebschGordanDet_one_one_two_int`, `TauCeti.clebschGordanDet_two_two_two_int`,
  `TauCeti.not_isHomogeneous_clebschGordanDet_one_one_one_int`): nonvanishing over every
  `[Nontrivial R]`, concrete integral witnesses, and sharpness of admissibility.
-/

@[expose] public section

open MvPolynomial

namespace TauCeti

/-! ### 1. Pairwise $2 \times 2$ Determinant Brackets -/

section PairBracket

/-- The pairwise $2 \times 2$ determinant bracket
$[i, j] \coloneqq X_i Y_j - Y_i X_j$ in `MvPolynomial (Fin 3 × Fin 2) R`, where
`X (i, 0)` represents $X_i$ and `X (i, 1)` represents $Y_i$. -/
noncomputable def pairBracket (R : Type*) [CommRing R] (i j : Fin 3) :
    MvPolynomial (Fin 3 × Fin 2) R :=
  X (i, 0) * X (j, 1) - X (i, 1) * X (j, 0)

/-- Definitional unfolding of `TauCeti.pairBracket`. -/
theorem pairBracket_def (R : Type*) [CommRing R] (i j : Fin 3) :
    pairBracket R i j = X (i, 0) * X (j, 1) - X (i, 1) * X (j, 0) :=
  rfl

/-- Antisymmetry of the determinant bracket: $[j, i] = -[i, j]$. -/
theorem pairBracket_swap (R : Type*) [CommRing R] (i j : Fin 3) :
    pairBracket R j i = -pairBracket R i j := by
  rw [pairBracket_def, pairBracket_def]
  ring

/-- Vanishing of the diagonal determinant bracket: $[i, i] = 0$. -/
@[simp, grind =]
theorem pairBracket_self (R : Type*) [CommRing R] (i : Fin 3) :
    pairBracket R i i = 0 := by
  rw [pairBracket_def]
  ring

/-- Base-change compatibility of `TauCeti.pairBracket` along any ring homomorphism. -/
@[simp]
theorem map_pairBracket {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j : Fin 3) :
    MvPolynomial.map f (pairBracket R i j) = pairBracket S i j := by
  simp [pairBracket_def]

/-- Each pairwise determinant bracket $[i, j]$ is homogeneous of total degree $2$. -/
theorem isHomogeneous_pairBracket (R : Type*) [CommRing R] (i j : Fin 3) :
    (pairBracket R i j).IsHomogeneous 2 := by
  rw [pairBracket_def]
  exact ((isHomogeneous_X R (i, 0)).mul (isHomogeneous_X R (j, 1))).sub
    ((isHomogeneous_X R (i, 1)).mul (isHomogeneous_X R (j, 0)))

end PairBracket

/-! ### 2. Matrix and Per-Component Scaling Actions on Triple Binary Variables -/

section Actions

/-- The $R$-algebra endomorphism of `MvPolynomial (Fin 3 × Fin 2) R` induced by a $2 \times 2$
matrix $g \in M_2(R)$, acting on each binary pair via
$X_{(i, j)} \mapsto g_{0 j} X_{(i, 0)} + g_{1 j} X_{(i, 1)}$ so that composition is a left
monoid action. -/
noncomputable def binaryTripleMatrixAct {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 3 × Fin 2) R →ₐ[R] MvPolynomial (Fin 3 × Fin 2) R :=
  MvPolynomial.aeval fun p ↦ g 0 p.2 • X (p.1, 0) + g 1 p.2 • X (p.1, 1)

/-- Definitional unfolding of `TauCeti.binaryTripleMatrixAct`. -/
theorem binaryTripleMatrixAct_def {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) :
    binaryTripleMatrixAct g =
      MvPolynomial.aeval fun p ↦ g 0 p.2 • X (p.1, 0) + g 1 p.2 • X (p.1, 1) :=
  rfl

/-- Evaluation of `TauCeti.binaryTripleMatrixAct` on the coordinate variable `X p`. -/
@[simp, grind =]
theorem binaryTripleMatrixAct_X {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (p : Fin 3 × Fin 2) :
    binaryTripleMatrixAct g (X p) = g 0 p.2 • X (p.1, 0) + g 1 p.2 • X (p.1, 1) := by
  rw [binaryTripleMatrixAct_def, aeval_X]

/-- The identity matrix acts trivially via `TauCeti.binaryTripleMatrixAct`. -/
@[simp]
theorem binaryTripleMatrixAct_one (R : Type*) [CommRing R] :
    binaryTripleMatrixAct (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
  fin_cases j <;> simp

/-- Matrix multiplication corresponds to composition of `TauCeti.binaryTripleMatrixAct`. -/
theorem binaryTripleMatrixAct_mul {R : Type*} [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R) :
    binaryTripleMatrixAct (g * h) =
      (binaryTripleMatrixAct g).comp (binaryTripleMatrixAct h) := by
  refine MvPolynomial.algHom_ext fun ⟨i, j⟩ ↦ ?_
  simp only [AlgHom.comp_apply, binaryTripleMatrixAct_X, map_add, map_smul, Fin.isValue,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Algebra.smul_def, algebraMap_eq, map_add, map_mul]
  ring

/-- Pointwise evaluation form of `TauCeti.binaryTripleMatrixAct_mul`. -/
theorem binaryTripleMatrixAct_mul_apply {R : Type*} [CommRing R] (g h : Matrix (Fin 2) (Fin 2) R)
    (p : MvPolynomial (Fin 3 × Fin 2) R) :
    binaryTripleMatrixAct (g * h) p =
      binaryTripleMatrixAct g (binaryTripleMatrixAct h p) := by
  rw [binaryTripleMatrixAct_mul, AlgHom.comp_apply]

/-- **Fundamental determinant semi-invariance**: every $2 \times 2$ determinant bracket $[i, j]$
scales by $\det(g)$ under `TauCeti.binaryTripleMatrixAct g`. -/
theorem binaryTripleMatrixAct_pairBracket {R : Type*} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 3) :
    binaryTripleMatrixAct g (pairBracket R i j) = C g.det * pairBracket R i j := by
  rw [pairBracket_def, map_sub, map_mul, map_mul]
  simp only [binaryTripleMatrixAct_X, Algebra.smul_def, algebraMap_eq, Matrix.det_fin_two,
    map_sub, map_mul]
  ring

/-- The $R$-algebra endomorphism of `MvPolynomial (Fin 3 × Fin 2) R` scaling the $k$-th variable
pair $(X_k, Y_k)$ by $t \in R$ while fixing the remaining coordinates. -/
noncomputable def scaleFactorAct {R : Type*} [CommRing R] (k : Fin 3) (t : R) :
    MvPolynomial (Fin 3 × Fin 2) R →ₐ[R] MvPolynomial (Fin 3 × Fin 2) R :=
  MvPolynomial.aeval fun p ↦ if p.1 = k then t • X p else X p

/-- Definitional unfolding of `TauCeti.scaleFactorAct`. -/
theorem scaleFactorAct_def {R : Type*} [CommRing R] (k : Fin 3) (t : R) :
    scaleFactorAct k t = MvPolynomial.aeval fun p ↦ if p.1 = k then t • X p else X p :=
  rfl

/-- Evaluation of `TauCeti.scaleFactorAct` on the coordinate variable `X p`. -/
@[simp, grind =]
theorem scaleFactorAct_X {R : Type*} [CommRing R] (k : Fin 3) (t : R) (p : Fin 3 × Fin 2) :
    scaleFactorAct k t (X p) = if p.1 = k then t • X p else X p := by
  rw [scaleFactorAct_def, aeval_X]

/-- Scaling by $1$ acts trivially via `TauCeti.scaleFactorAct`. -/
@[simp]
theorem scaleFactorAct_one {R : Type*} [CommRing R] (k : Fin 3) :
    scaleFactorAct k (1 : R) = AlgHom.id R _ := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  simp only [scaleFactorAct_X, one_smul, ite_self, AlgHom.coe_id, id_eq]

/-- Composition of `TauCeti.scaleFactorAct` on the same component multiplies the scalars. -/
theorem scaleFactorAct_mul {R : Type*} [CommRing R] (k : Fin 3) (s t : R) :
    scaleFactorAct k (s * t) = (scaleFactorAct k s).comp (scaleFactorAct k t) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  simp only [AlgHom.comp_apply, scaleFactorAct_X]
  split_ifs with h
  · rw [map_smul, scaleFactorAct_X, ite_eq_left h, smul_smul, mul_comm]
  · rw [scaleFactorAct_X, ite_eq_right h]

/-- Scaling action on a pairwise determinant bracket $[i, j]$. -/
theorem scaleFactorAct_pairBracket {R : Type*} [CommRing R] (k : Fin 3) (t : R) (i j : Fin 3) :
    scaleFactorAct k t (pairBracket R i j) =
      C ((if i = k then t else 1) * (if j = k then t else 1)) * pairBracket R i j := by
  rw [pairBracket_def, map_sub, map_mul, map_mul]
  simp only [scaleFactorAct_X, Algebra.smul_def, algebraMap_eq]
  split_ifs <;> simp only [map_mul, map_one] <;> ring

end Actions

/-! ### 3. The Clebsch–Gordan Determinant Polynomial and Its Invariance Laws -/

section ClebschGordanDet

/-- The classical Clebsch–Gordan determinant polynomial $\mathrm{Det}^{(r_1, r_2, r_3)}$ in
$R[X_0, Y_0, X_1, Y_1, X_2, Y_2]$, defined as
$[0, 1]^{(r_1 + r_2 + r_3)/2 - r_3} [1, 2]^{(r_1 + r_2 + r_3)/2 - r_1}
[2, 0]^{(r_1 + r_2 + r_3)/2 - r_2}$. -/
noncomputable def clebschGordanDet (R : Type*) [CommRing R] (r₁ r₂ r₃ : ℕ) :
    MvPolynomial (Fin 3 × Fin 2) R :=
  pairBracket R 0 1 ^ ((r₁ + r₂ + r₃) / 2 - r₃) *
    pairBracket R 1 2 ^ ((r₁ + r₂ + r₃) / 2 - r₁) *
    pairBracket R 2 0 ^ ((r₁ + r₂ + r₃) / 2 - r₂)

/-- Definitional unfolding of `TauCeti.clebschGordanDet`. -/
theorem clebschGordanDet_def (R : Type*) [CommRing R] (r₁ r₂ r₃ : ℕ) :
    clebschGordanDet R r₁ r₂ r₃ =
      pairBracket R 0 1 ^ ((r₁ + r₂ + r₃) / 2 - r₃) *
        pairBracket R 1 2 ^ ((r₁ + r₂ + r₃) / 2 - r₁) *
        pairBracket R 2 0 ^ ((r₁ + r₂ + r₃) / 2 - r₂) :=
  rfl

/-- For $(0, 0, 0)$, the Clebsch–Gordan determinant polynomial equals $1$. -/
@[simp]
theorem clebschGordanDet_zero (R : Type*) [CommRing R] :
    clebschGordanDet R 0 0 0 = 1 := by
  simp [clebschGordanDet_def]

/-- For $(1, 1, 2)$, the Clebsch–Gordan determinant polynomial equals $[1, 2] [2, 0]$. -/
@[simp]
theorem clebschGordanDet_one_one_two (R : Type*) [CommRing R] :
    clebschGordanDet R 1 1 2 = pairBracket R 1 2 * pairBracket R 2 0 := by
  simp [clebschGordanDet_def]

/-- For $(2, 2, 2)$, the Clebsch–Gordan determinant polynomial equals $[0, 1] [1, 2] [2, 0]$. -/
theorem clebschGordanDet_two_two_two (R : Type*) [CommRing R] :
    clebschGordanDet R 2 2 2 = pairBracket R 0 1 * pairBracket R 1 2 * pairBracket R 2 0 := by
  simp [clebschGordanDet_def]

/-- Base-change compatibility of `TauCeti.clebschGordanDet` along any ring homomorphism. -/
@[simp]
theorem map_clebschGordanDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r₁ r₂ r₃ : ℕ) :
    MvPolynomial.map f (clebschGordanDet R r₁ r₂ r₃) = clebschGordanDet S r₁ r₂ r₃ := by
  simp [clebschGordanDet_def]

private theorem clebschGordan_exponent_sum {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) :
    ((r₁ + r₂ + r₃) / 2 - r₃) + ((r₁ + r₂ + r₃) / 2 - r₁) + ((r₁ + r₂ + r₃) / 2 - r₂) =
      (r₁ + r₂ + r₃) / 2 := by
  rcases SU2.isClebschGordanTriple_iff.mp h with ⟨h1, h2, h3, k, hk⟩
  omega

private theorem clebschGordan_pair_zero {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) :
    ((r₁ + r₂ + r₃) / 2 - r₃) + ((r₁ + r₂ + r₃) / 2 - r₂) = r₁ := by
  rcases SU2.isClebschGordanTriple_iff.mp h with ⟨h1, h2, h3, k, hk⟩
  omega

private theorem clebschGordan_pair_one {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) :
    ((r₁ + r₂ + r₃) / 2 - r₃) + ((r₁ + r₂ + r₃) / 2 - r₁) = r₂ := by
  rcases SU2.isClebschGordanTriple_iff.mp h with ⟨h1, h2, h3, k, hk⟩
  omega

private theorem clebschGordan_pair_two {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) :
    ((r₁ + r₂ + r₃) / 2 - r₁) + ((r₁ + r₂ + r₃) / 2 - r₂) = r₃ := by
  rcases SU2.isClebschGordanTriple_iff.mp h with ⟨h1, h2, h3, k, hk⟩
  omega

/-- **$M_2(R)$ semi-invariance of $\mathrm{Det}^{\mathbf{r}}$**: for any admissible Clebsch–Gordan
triple $(r_1, r_2, r_3)$ and any matrix $g \in M_2(R)$, `TauCeti.binaryTripleMatrixAct g`
multiplies `TauCeti.clebschGordanDet R r₁ r₂ r₃` by $\det(g)^{(r_1 + r_2 + r_3)/2}$. -/
theorem binaryTripleMatrixAct_clebschGordanDet {R : Type*} [CommRing R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) (g : Matrix (Fin 2) (Fin 2) R) :
    binaryTripleMatrixAct g (clebschGordanDet R r₁ r₂ r₃) =
      C (g.det ^ ((r₁ + r₂ + r₃) / 2)) * clebschGordanDet R r₁ r₂ r₃ := by
  rw [clebschGordanDet_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    binaryTripleMatrixAct_pairBracket, binaryTripleMatrixAct_pairBracket,
    binaryTripleMatrixAct_pairBracket]
  simp only [mul_pow, ← map_pow]
  rw [show C (g.det ^ ((r₁ + r₂ + r₃) / 2 - r₃)) * pairBracket R 0 1 ^ ((r₁ + r₂ + r₃) / 2 - r₃) *
      (C (g.det ^ ((r₁ + r₂ + r₃) / 2 - r₁)) * pairBracket R 1 2 ^ ((r₁ + r₂ + r₃) / 2 - r₁)) *
      (C (g.det ^ ((r₁ + r₂ + r₃) / 2 - r₂)) * pairBracket R 2 0 ^ ((r₁ + r₂ + r₃) / 2 - r₂)) =
      C (g.det ^ (((r₁ + r₂ + r₃) / 2 - r₃) + ((r₁ + r₂ + r₃) / 2 - r₁) +
        ((r₁ + r₂ + r₃) / 2 - r₂))) *
        (pairBracket R 0 1 ^ ((r₁ + r₂ + r₃) / 2 - r₃) *
          pairBracket R 1 2 ^ ((r₁ + r₂ + r₃) / 2 - r₁) *
          pairBracket R 2 0 ^ ((r₁ + r₂ + r₃) / 2 - r₂)) by
    simp only [pow_add, map_mul]
    ring]
  rw [clebschGordan_exponent_sum h]

/-- **$\mathrm{GL}_2(R)$ semi-invariance of $\mathrm{Det}^{\mathbf{r}}$**: for any admissible
Clebsch–Gordan triple $(r_1, r_2, r_3)$ and any $g \in \mathrm{GL}_2(R)$,
`TauCeti.binaryTripleMatrixAct (g : Matrix (Fin 2) (Fin 2) R)` scales
`TauCeti.clebschGordanDet R r₁ r₂ r₃` by $\det(g)^{(r_1 + r_2 + r_3)/2}$. -/
theorem binaryTripleMatrixAct_gl_clebschGordanDet {R : Type*} [CommRing R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    binaryTripleMatrixAct (g : Matrix (Fin 2) (Fin 2) R) (clebschGordanDet R r₁ r₂ r₃) =
      C (((g.det : Rˣ) : R) ^ ((r₁ + r₂ + r₃) / 2)) * clebschGordanDet R r₁ r₂ r₃ :=
  binaryTripleMatrixAct_clebschGordanDet h (g : Matrix (Fin 2) (Fin 2) R)

/-- **$\mathrm{SL}_2(R)$ invariance of $\mathrm{Det}^{\mathbf{r}}$**: every matrix
$g \in \mathrm{SL}_2(R)$ fixes `TauCeti.clebschGordanDet R r₁ r₂ r₃` unconditionally. -/
theorem binaryTripleMatrixAct_sl_clebschGordanDet {R : Type*} [CommRing R] (r₁ r₂ r₃ : ℕ)
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    binaryTripleMatrixAct g.1 (clebschGordanDet R r₁ r₂ r₃) = clebschGordanDet R r₁ r₂ r₃ := by
  rw [clebschGordanDet_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    binaryTripleMatrixAct_pairBracket, binaryTripleMatrixAct_pairBracket,
    binaryTripleMatrixAct_pairBracket, g.prop, map_one, one_mul, one_mul, one_mul]

/-- **First-component homogeneity**: for an admissible triple $(r_1, r_2, r_3)$, scaling
$(X_0, Y_0)$ by $t \in R$ scales `TauCeti.clebschGordanDet R r₁ r₂ r₃` by $t^{r_1}$. -/
theorem scaleFactorAct_zero_clebschGordanDet {R : Type*} [CommRing R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) (t : R) :
    scaleFactorAct 0 t (clebschGordanDet R r₁ r₂ r₃) =
      C (t ^ r₁) * clebschGordanDet R r₁ r₂ r₃ := by
  have hpow : t ^ r₁ = t ^ ((r₁ + r₂ + r₃) / 2 - r₃) * t ^ ((r₁ + r₂ + r₃) / 2 - r₂) := by
    rw [← pow_add, clebschGordan_pair_zero h]
  rw [clebschGordanDet_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    scaleFactorAct_pairBracket, scaleFactorAct_pairBracket, scaleFactorAct_pairBracket]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, one_mul, mul_pow, ← map_pow, map_one]
  rw [hpow, map_mul]
  ring

/-- **Second-component homogeneity**: for an admissible triple $(r_1, r_2, r_3)$, scaling
$(X_1, Y_1)$ by $t \in R$ scales `TauCeti.clebschGordanDet R r₁ r₂ r₃` by $t^{r_2}$. -/
theorem scaleFactorAct_one_clebschGordanDet {R : Type*} [CommRing R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) (t : R) :
    scaleFactorAct 1 t (clebschGordanDet R r₁ r₂ r₃) =
      C (t ^ r₂) * clebschGordanDet R r₁ r₂ r₃ := by
  have hpow : t ^ r₂ = t ^ ((r₁ + r₂ + r₃) / 2 - r₃) * t ^ ((r₁ + r₂ + r₃) / 2 - r₁) := by
    rw [← pow_add, clebschGordan_pair_one h]
  rw [clebschGordanDet_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    scaleFactorAct_pairBracket, scaleFactorAct_pairBracket, scaleFactorAct_pairBracket]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, one_mul, mul_pow, ← map_pow, map_one]
  rw [hpow, map_mul]
  ring

/-- **Third-component homogeneity**: for an admissible triple $(r_1, r_2, r_3)$, scaling
$(X_2, Y_2)$ by $t \in R$ scales `TauCeti.clebschGordanDet R r₁ r₂ r₃` by $t^{r_3}$. -/
theorem scaleFactorAct_two_clebschGordanDet {R : Type*} [CommRing R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) (t : R) :
    scaleFactorAct 2 t (clebschGordanDet R r₁ r₂ r₃) =
      C (t ^ r₃) * clebschGordanDet R r₁ r₂ r₃ := by
  have hpow : t ^ r₃ = t ^ ((r₁ + r₂ + r₃) / 2 - r₁) * t ^ ((r₁ + r₂ + r₃) / 2 - r₂) := by
    rw [← pow_add, clebschGordan_pair_two h]
  rw [clebschGordanDet_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    scaleFactorAct_pairBracket, scaleFactorAct_pairBracket, scaleFactorAct_pairBracket]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, one_mul, mul_pow, ← map_pow, map_one]
  rw [hpow, map_mul]
  ring

/-- **Unified per-component homogeneity**: for an admissible triple $(r_1, r_2, r_3)$ and any
component index $k \in \mathrm{Fin}\, 3$, scaling $(X_k, Y_k)$ by $t \in R$ scales
`TauCeti.clebschGordanDet R r₁ r₂ r₃` by $t^{r_k}$. -/
theorem scaleFactorAct_clebschGordanDet {R : Type*} [CommRing R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) (k : Fin 3) (t : R) :
    scaleFactorAct k t (clebschGordanDet R r₁ r₂ r₃) =
      C (t ^ (![r₁, r₂, r₃] k)) * clebschGordanDet R r₁ r₂ r₃ := by
  fin_cases k
  · exact scaleFactorAct_zero_clebschGordanDet h t
  · exact scaleFactorAct_one_clebschGordanDet h t
  · exact scaleFactorAct_two_clebschGordanDet h t

/-- **Total homogeneity of $\mathrm{Det}^{\mathbf{r}}$**: for any admissible Clebsch–Gordan triple
$(r_1, r_2, r_3)$, `TauCeti.clebschGordanDet R r₁ r₂ r₃` is homogeneous of total degree
$r_1 + r_2 + r_3$. -/
theorem isHomogeneous_clebschGordanDet (R : Type*) [CommRing R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) :
    (clebschGordanDet R r₁ r₂ r₃).IsHomogeneous (r₁ + r₂ + r₃) := by
  have hdeg :
      2 * ((r₁ + r₂ + r₃) / 2 - r₃) + 2 * ((r₁ + r₂ + r₃) / 2 - r₁) +
          2 * ((r₁ + r₂ + r₃) / 2 - r₂) =
        r₁ + r₂ + r₃ := by
    rcases SU2.isClebschGordanTriple_iff.mp h with ⟨h1, h2, h3, k, hk⟩
    omega
  have hhom :=
    (((isHomogeneous_pairBracket R 0 1).pow ((r₁ + r₂ + r₃) / 2 - r₃)).mul
      ((isHomogeneous_pairBracket R 1 2).pow ((r₁ + r₂ + r₃) / 2 - r₁))).mul
      ((isHomogeneous_pairBracket R 2 0).pow ((r₁ + r₂ + r₃) / 2 - r₂))
  rw [hdeg] at hhom
  rw [clebschGordanDet_def]
  exact hhom

end ClebschGordanDet

/-! ### 4. Universal Nonvanishing and Integral Witnesses -/

section NonvanishingAndWitnesses

private def nonvanishingPoint (R : Type*) [CommRing R] : Fin 3 × Fin 2 → R
  | (0, 0) => 1
  | (0, 1) => 0
  | (1, 0) => 0
  | (1, 1) => 1
  | (2, 0) => 1
  | (2, 1) => 1

private theorem eval_nonvanishingPoint_pairBracket_zero_one (R : Type*) [CommRing R] :
    eval (nonvanishingPoint R) (pairBracket R 0 1) = 1 := by
  simp [pairBracket_def, nonvanishingPoint]

private theorem eval_nonvanishingPoint_pairBracket_one_two (R : Type*) [CommRing R] :
    eval (nonvanishingPoint R) (pairBracket R 1 2) = -1 := by
  simp [pairBracket_def, nonvanishingPoint]

private theorem eval_nonvanishingPoint_pairBracket_two_zero (R : Type*) [CommRing R] :
    eval (nonvanishingPoint R) (pairBracket R 2 0) = -1 := by
  simp [pairBracket_def, nonvanishingPoint]

/-- **Nonvanishing over every nontrivial commutative ring**: for any admissible Clebsch–Gordan
triple $(r_1, r_2, r_3)$ and any nontrivial commutative ring $R$, the Clebsch–Gordan determinant
polynomial `TauCeti.clebschGordanDet R r₁ r₂ r₃` is nonzero; at $(X_0, Y_0) = (1, 0)$,
$(X_1, Y_1) = (0, 1)$, $(X_2, Y_2) = (1, 1)$ the three brackets evaluate to $(1, -1, -1)$ so
$\mathrm{Det}^{\mathbf{r}}$ evaluates to $(-1)^{r_3}$. -/
theorem clebschGordanDet_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {r₁ r₂ r₃ : ℕ}
    (h : SU2.IsClebschGordanTriple r₁ r₂ r₃) :
    clebschGordanDet R r₁ r₂ r₃ ≠ 0 := by
  intro hzero
  have heval : eval (nonvanishingPoint R) (clebschGordanDet R r₁ r₂ r₃) = 0 := by
    rw [hzero, map_zero]
  rw [clebschGordanDet_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    eval_nonvanishingPoint_pairBracket_zero_one, eval_nonvanishingPoint_pairBracket_one_two,
    eval_nonvanishingPoint_pairBracket_two_zero, one_pow, one_mul, ← pow_add,
    clebschGordan_pair_two h] at heval
  exact (isUnit_one.neg.pow r₃).ne_zero heval

/-- Integral witness for $(0, 0, 0)$: admissibility, nonvanishing, and degree-$0$ homogeneity. -/
theorem clebschGordanDet_zero_int :
    SU2.IsClebschGordanTriple 0 0 0 ∧
      clebschGordanDet ℤ 0 0 0 = 1 ∧
      clebschGordanDet ℤ 0 0 0 ≠ 0 ∧
      (clebschGordanDet ℤ 0 0 0).IsHomogeneous 0 := by
  have h : SU2.IsClebschGordanTriple 0 0 0 := by decide
  exact ⟨h, clebschGordanDet_zero ℤ, clebschGordanDet_ne_zero h,
    isHomogeneous_clebschGordanDet ℤ h⟩

/-- Integral witness for $(1, 1, 2)$: admissibility, nonvanishing, and degree-$4$ homogeneity. -/
theorem clebschGordanDet_one_one_two_int :
    SU2.IsClebschGordanTriple 1 1 2 ∧
      clebschGordanDet ℤ 1 1 2 = pairBracket ℤ 1 2 * pairBracket ℤ 2 0 ∧
      clebschGordanDet ℤ 1 1 2 ≠ 0 ∧
      (clebschGordanDet ℤ 1 1 2).IsHomogeneous 4 :=
  ⟨SU2.isClebschGordanTriple_one_one_two, clebschGordanDet_one_one_two ℤ,
    clebschGordanDet_ne_zero SU2.isClebschGordanTriple_one_one_two,
    isHomogeneous_clebschGordanDet ℤ SU2.isClebschGordanTriple_one_one_two⟩

/-- Integral witness for $(2, 2, 2)$: admissibility, nonvanishing, and degree-$6$ homogeneity. -/
theorem clebschGordanDet_two_two_two_int :
    SU2.IsClebschGordanTriple 2 2 2 ∧
      clebschGordanDet ℤ 2 2 2 = pairBracket ℤ 0 1 * pairBracket ℤ 1 2 * pairBracket ℤ 2 0 ∧
      clebschGordanDet ℤ 2 2 2 ≠ 0 ∧
      (clebschGordanDet ℤ 2 2 2).IsHomogeneous 6 := by
  have h : SU2.IsClebschGordanTriple 2 2 2 := by decide
  exact ⟨h, clebschGordanDet_two_two_two ℤ, clebschGordanDet_ne_zero h,
    isHomogeneous_clebschGordanDet ℤ h⟩

/-- Sharpness witness: for the non-admissible triple $(1, 1, 1)$, `clebschGordanDet ℤ 1 1 1 = 1`
is homogeneous of degree $0$ and fails to be homogeneous of degree $1 + 1 + 1 = 3$. -/
theorem not_isHomogeneous_clebschGordanDet_one_one_one_int :
    ¬ SU2.IsClebschGordanTriple 1 1 1 ∧
      clebschGordanDet ℤ 1 1 1 = 1 ∧
      ¬ (clebschGordanDet ℤ 1 1 1).IsHomogeneous 3 := by
  have h1 : clebschGordanDet ℤ 1 1 1 = 1 := by simp [clebschGordanDet_def]
  refine ⟨SU2.not_isClebschGordanTriple_one_one_one, h1, fun h ↦ ?_⟩
  rw [h1] at h
  have h0 : (1 : MvPolynomial (Fin 3 × Fin 2) ℤ).IsHomogeneous 0 :=
    @isHomogeneous_one (Fin 3 × Fin 2) ℤ _
  have h03 : (0 : ℕ) = 3 := h0.inj_right h one_ne_zero
  omega

end NonvanishingAndWitnesses

end TauCeti
