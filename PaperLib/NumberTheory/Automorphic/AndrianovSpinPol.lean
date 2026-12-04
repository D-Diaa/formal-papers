module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

import Mathlib.Tactic

/-!
# Degree-4 Andrianov Spinor Euler Polynomials for Genus-2 Siegel Eigenforms

Algebraic, representation-theoretic, formal power-series, and real-analytic theory of the degree-4
spinor reciprocal Euler polynomial attached to a genus-2 Siegel Hecke eigenform
$F \in S_k(\mathrm{Sp}_4(\mathbb{Z}))$ at an unramified prime $p$, following A. N. Andrianov
(*Russian Math. Surveys* **29**, no. 3, 1974, Theorem 1.3.2) and S. Böcherer and R. Schmidt
(*Ann. Inst. Fourier* **50**, 2000, Section 1):

* **Siegel Hecke eigenpairs and degree-4 spinor polynomials**: `SiegelHeckeEigenpair`,
  `andrianovQuadCoeff`, `andrianovSpinorPoly`, `andrianovSpinorEval`, `spinorEulerFactor`,
  coefficient extraction in degrees $0$ through $4$, exact degree $4$ over integral domains, and
  compatibility between polynomial and scalar evaluation.
* **Spinor Satake roots and factored Euler polynomials**: `SpinorSatakeRoot`, `similitudeProd`,
  `IsSymplecticNormalized`, `spinorRootVec`, `satakeSpinorPoly`, `satakeSpinorEval`, symplectic
  root-pair duality, and symmetric-function identities.
* **Andrianov's spherical Hecke relation and $W(\mathrm{GSp}_4) \cong D_4$ invariance**:
  `eigenpairOfSatake`, `andrianov_spinor_poly_eq_satake`, hyperoctahedral Weyl generators
  `weylSwap12`, `weylReflect1`, `weylReflect2`, and exact symplectic reciprocal functional
  equations `andrianovSpinorEval_reciprocal_symm` and `spinorEulerFactor_reciprocal_symm`.
* **Rational prime-power Hecke generating series**: `heckePrimePowerSeq`, `heckePrimePowerSeries`,
  `andrianovNumeratorSeries`, `andrianov_hecke_powerSeries_mul`, formal power-series uniqueness,
  and 4-fold Cauchy symmetric-function decomposition `completeSymSpinor`.
* **Saito-Kurokawa and Siegel Eisenstein factorizations, Ramanujan-Weissauer convergence, ground
  realizations, and sharpness**: `saitoKurokawaEigenpair`, `siegelEisensteinSatake`,
  `IsRamanujanTempered`, convergent Dirichlet-Euler identities over $\mathbb{R}$, six closed
  ground realizations over $\mathbb{Q}$ (including Igusa cusp forms $\chi_{10}$ and $\chi_{12}$),
  and four sharpness theorems isolating every hypothesis.
-/

@[expose] public section

namespace NumberTheory.Automorphic.AndrianovSpinPol

open scoped BigOperators

private theorem coeff_quartic {K : Type*} [CommRing K] (c1 c2 c3 c4 : K) (n : ℕ) :
    (1 - Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 -
        Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c4 * Polynomial.X ^ 4).coeff n =
      (if n = 0 then 1 else 0) - (if 1 = n then c1 else 0) + (if n = 2 then c2 else 0) -
        (if n = 3 then c3 else 0) + (if n = 4 then c4 else 0) := by
  simp [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-! ### Siegel Hecke eigenpairs and degree-4 spinor polynomials -/

/-- Arithmetic Hecke eigenvalue pair $(\lambda_F(p), \lambda_F(p^2))$ of a genus-2 Siegel modular
eigenform of weight $k$ at an unramified prime $p$. -/
structure SiegelHeckeEigenpair (K : Type*) where
  /-- Hecke eigenvalue $\lambda_F(p)$ of the similitudes-$p$ operator $T(p)$. -/
  lamP : K
  /-- Hecke eigenvalue $\lambda_F(p^2)$ of the similitudes-$p^2$ operator $T(p^2)$. -/
  lamP2 : K
  /-- Scalar modular weight $k$ of the genus-2 Siegel eigenform. -/
  weight : ℕ
  /-- Unramified rational prime base $p$. -/
  primeBase : ℕ

/-- Degree-2 coefficient $\lambda_F(p)^2 - \lambda_F(p^2) - p^{2k - 4}$ of the Andrianov spinor
reciprocal Euler polynomial. -/
def andrianovQuadCoeff {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) : K :=
  E.lamP ^ 2 - E.lamP2 - (E.primeBase : K) ^ (2 * E.weight - 4)

/-- Degree-4 Andrianov spinor reciprocal Euler polynomial
$Q_{F, p}(X) = 1 - \lambda_F(p) X + (\lambda_F(p)^2 - \lambda_F(p^2) - p^{2k - 4}) X^2
- \lambda_F(p) p^{2k - 3} X^3 + p^{4k - 6} X^4$ in $K[X]$. -/
noncomputable def andrianovSpinorPoly {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) : Polynomial K :=
  1 - Polynomial.C E.lamP * Polynomial.X +
    Polynomial.C (andrianovQuadCoeff E) * Polynomial.X ^ 2 -
    Polynomial.C (E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3)) * Polynomial.X ^ 3 +
    Polynomial.C ((E.primeBase : K) ^ (4 * E.weight - 6)) * Polynomial.X ^ 4

/-- Direct scalar evaluation $Q_{F, p}(x)$ of the degree-4 Andrianov spinor polynomial at $x$. -/
def andrianovSpinorEval {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) (x : K) : K :=
  1 - E.lamP * x + andrianovQuadCoeff E * x ^ 2 -
    E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3) * x ^ 3 +
    (E.primeBase : K) ^ (4 * E.weight - 6) * x ^ 4

/-- Local spinor Euler factor $Q_{F, p}(x)^{-1}$ attached to a genus-2 Siegel Hecke eigenpair. -/
def spinorEulerFactor {K : Type*} [Field K] (E : SiegelHeckeEigenpair K) (x : K) : K :=
  (andrianovSpinorEval E x)⁻¹

/-- Explicit formula for the degree-2 coefficient `andrianovQuadCoeff` when $k \ge 2$. -/
theorem andrianovQuadCoeff_eq {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K)
    (_hk : 2 ≤ E.weight) :
    andrianovQuadCoeff E = E.lamP ^ 2 - E.lamP2 - (E.primeBase : K) ^ (2 * E.weight - 4) := rfl

/-- Constant term $Q_{F, p}[0] = 1$ of the Andrianov spinor polynomial. -/
@[scoped simp]
theorem coeff_andrianovSpinorPoly_zero {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) :
    (andrianovSpinorPoly E).coeff 0 = 1 := by
  rw [andrianovSpinorPoly, coeff_quartic]
  simp

/-- Linear coefficient $Q_{F, p}[1] = -\lambda_F(p)$ of the Andrianov spinor polynomial. -/
@[scoped simp]
theorem coeff_andrianovSpinorPoly_one {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) :
    (andrianovSpinorPoly E).coeff 1 = -E.lamP := by
  rw [andrianovSpinorPoly, coeff_quartic]
  simp

/-- Quadratic coefficient $Q_{F, p}[2] = \lambda_F(p)^2 - \lambda_F(p^2) - p^{2k - 4}$ of the
Andrianov spinor polynomial for weight $k \ge 2$. -/
theorem coeff_andrianovSpinorPoly_two {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K)
    (_hk : 2 ≤ E.weight) : (andrianovSpinorPoly E).coeff 2 = andrianovQuadCoeff E := by
  rw [andrianovSpinorPoly, coeff_quartic]
  simp

/-- Cubic coefficient $Q_{F, p}[3] = -\lambda_F(p) p^{2k - 3}$ of the Andrianov spinor polynomial
for weight $k \ge 2$. -/
theorem coeff_andrianovSpinorPoly_three {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K)
    (_hk : 2 ≤ E.weight) :
    (andrianovSpinorPoly E).coeff 3 = -(E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3)) := by
  rw [andrianovSpinorPoly, coeff_quartic]
  simp

/-- Quartic coefficient $Q_{F, p}[4] = p^{4k - 6}$ of the Andrianov spinor polynomial for weight
$k \ge 2$. -/
theorem coeff_andrianovSpinorPoly_four {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K)
    (_hk : 2 ≤ E.weight) :
    (andrianovSpinorPoly E).coeff 4 = (E.primeBase : K) ^ (4 * E.weight - 6) := by
  rw [andrianovSpinorPoly, coeff_quartic]
  simp

/-- All coefficients of `andrianovSpinorPoly` above degree $4$ vanish identically. -/
theorem coeff_andrianovSpinorPoly_of_four_lt {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) {n : ℕ} (hn : 4 < n) : (andrianovSpinorPoly E).coeff n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 ≠ n := by omega
  have hn2 : n ≠ 2 := by omega
  have hn3 : n ≠ 3 := by omega
  have hn4 : n ≠ 4 := by omega
  rw [andrianovSpinorPoly, coeff_quartic]
  simp [hn0, hn1, hn2, hn3, hn4]

/-- The degree of `andrianovSpinorPoly` never exceeds $4$. -/
theorem natDegree_andrianovSpinorPoly_le {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) :
    (andrianovSpinorPoly E).natDegree ≤ 4 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact coeff_andrianovSpinorPoly_of_four_lt E hn

/-- Over a domain with $(p : K) \ne 0$ and weight $k \ge 2$, `andrianovSpinorPoly` has exact
degree $4$ and leading coefficient $p^{4k - 6}$. -/
theorem natDegree_andrianovSpinorPoly {K : Type*} [CommRing K] [NoZeroDivisors K]
    (E : SiegelHeckeEigenpair K) (hk : 2 ≤ E.weight) (hp : (E.primeBase : K) ≠ 0) :
    (andrianovSpinorPoly E).natDegree = 4 ∧
      (andrianovSpinorPoly E).leadingCoeff = (E.primeBase : K) ^ (4 * E.weight - 6) := by
  have hc4 := coeff_andrianovSpinorPoly_four E hk
  have hdeg : (andrianovSpinorPoly E).natDegree = 4 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_andrianovSpinorPoly_le E)
    rw [hc4]
    exact pow_ne_zero _ hp
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hc4]

/-- Polynomial evaluation of `andrianovSpinorPoly` agrees with `andrianovSpinorEval`. -/
@[scoped simp]
theorem eval_andrianovSpinorPoly {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) (x : K) :
    (andrianovSpinorPoly E).eval x = andrianovSpinorEval E x := by
  simp [andrianovSpinorPoly, andrianovSpinorEval]

/-- At $x = 0$, the scalar spinor polynomial evaluates to $1$. -/
@[scoped simp]
theorem andrianovSpinorEval_zero {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) :
    andrianovSpinorEval E 0 = 1 := by simp [andrianovSpinorEval]

/-- Nonvanishing of `andrianovSpinorEval` makes `spinorEulerFactor` its exact multiplicative
inverse. -/
theorem spinorEulerFactor_mul_eval {K : Type*} [Field K] (E : SiegelHeckeEigenpair K) (x : K)
    (hne : andrianovSpinorEval E x ≠ 0) :
    spinorEulerFactor E x * andrianovSpinorEval E x = 1 ∧ spinorEulerFactor E x ≠ 0 :=
  ⟨by simp [spinorEulerFactor, inv_mul_cancel₀ hne], by simp [spinorEulerFactor, hne]⟩

/-! ### Spinor Satake roots and factored degree-4 Euler polynomials -/

/-- Unramified $\mathrm{GSp}_4$ Satake parameter $(\alpha_0, \alpha_1, \alpha_2)$ at weight $k$
and prime $p$, governing the 4-dimensional spinor representation of $\mathrm{Spin}_5$. -/
structure SpinorSatakeRoot (K : Type*) where
  /-- Base Satake root $\alpha_0$. -/
  alpha0 : K
  /-- First relative Satake cocharacter parameter $\alpha_1$. -/
  alpha1 : K
  /-- Second relative Satake cocharacter parameter $\alpha_2$. -/
  alpha2 : K
  /-- Scalar modular weight $k$. -/
  weight : ℕ
  /-- Unramified rational prime base $p$. -/
  primeBase : ℕ

/-- Central symplectic similitude invariant $\alpha_0^2 \alpha_1 \alpha_2$ of a $\mathrm{GSp}_4$
Satake parameter. -/
def similitudeProd {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) : K :=
  S.alpha0 ^ 2 * S.alpha1 * S.alpha2

/-- Weight-$k$ symplectic normalization predicate requiring $k \ge 2$, $p \ge 2$, and central
character identity $\alpha_0^2 \alpha_1 \alpha_2 = p^{2k - 3}$. -/
def IsSymplecticNormalized {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) : Prop :=
  2 ≤ S.weight ∧ 2 ≤ S.primeBase ∧ similitudeProd S = (S.primeBase : K) ^ (2 * S.weight - 3)

/-- Explicit 4-tuple $(\alpha_0, \alpha_0 \alpha_1, \alpha_0 \alpha_2, \alpha_0 \alpha_1 \alpha_2)$
of eigenvalues on the 4-dimensional spin representation of $\mathrm{GSpin}_5$. -/
def spinorRootVec {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) : Fin 4 → K :=
  ![S.alpha0, S.alpha0 * S.alpha1, S.alpha0 * S.alpha2, S.alpha0 * S.alpha1 * S.alpha2]

/-- Factored degree-4 Satake spinor reciprocal polynomial
$(1 - \alpha_0 X)(1 - \alpha_0 \alpha_1 X)(1 - \alpha_0 \alpha_2 X)
(1 - \alpha_0 \alpha_1 \alpha_2 X)$. -/
noncomputable def satakeSpinorPoly {K : Type*} [CommRing K]
    (S : SpinorSatakeRoot K) : Polynomial K :=
  (1 - Polynomial.C S.alpha0 * Polynomial.X) *
    (1 - Polynomial.C (S.alpha0 * S.alpha1) * Polynomial.X) *
    (1 - Polynomial.C (S.alpha0 * S.alpha2) * Polynomial.X) *
    (1 - Polynomial.C (S.alpha0 * S.alpha1 * S.alpha2) * Polynomial.X)

/-- Direct scalar evaluation $\prod_{i=0}^3 (1 - \beta_i x)$ of the Satake spinor polynomial. -/
def satakeSpinorEval {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) (x : K) : K :=
  ∏ i : Fin 4, (1 - spinorRootVec S i * x)

/-- Unfolded characterization of `IsSymplecticNormalized` in terms of the Satake coordinates. -/
theorem isSymplecticNormalized_iff {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) :
    IsSymplecticNormalized S ↔
      2 ≤ S.weight ∧ 2 ≤ S.primeBase ∧
        S.alpha0 ^ 2 * S.alpha1 * S.alpha2 = (S.primeBase : K) ^ (2 * S.weight - 3) := Iff.rfl

/-- Opposite pairs of the 4 spinor eigenvalues multiply to the central similitude invariant
`similitudeProd`. -/
theorem spinorRootVec_pair_duality {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) :
    spinorRootVec S 0 * spinorRootVec S 3 = similitudeProd S ∧
      spinorRootVec S 1 * spinorRootVec S 2 = similitudeProd S := by
  refine ⟨?_, ?_⟩
  · simp only [spinorRootVec, similitudeProd, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  · simp only [spinorRootVec, similitudeProd, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- The trace and determinant of the 4-dimensional spinor eigenvalue vector equal
$\alpha_0(1 + \alpha_1)(1 + \alpha_2)$ and $(\alpha_0^2 \alpha_1 \alpha_2)^2$. -/
theorem sum_and_prod_spinorRootVec {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) :
    (∑ i : Fin 4, spinorRootVec S i) = S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2) ∧
      (∏ i : Fin 4, spinorRootVec S i) = similitudeProd S ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_four]
    simp only [spinorRootVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [Fin.prod_univ_four]
    simp only [spinorRootVec, similitudeProd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- The factored Satake polynomial `satakeSpinorPoly` equals the 4-fold product over
`spinorRootVec`. -/
theorem satakeSpinorPoly_eq_prod_fin4 {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) :
    satakeSpinorPoly S = ∏ i : Fin 4, (1 - Polynomial.C (spinorRootVec S i) * Polynomial.X) := by
  rw [Fin.prod_univ_four]
  simp only [satakeSpinorPoly, spinorRootVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]

/-- Polynomial evaluation of `satakeSpinorPoly` agrees identically with `satakeSpinorEval`. -/
@[scoped simp]
theorem eval_satakeSpinorPoly {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) (x : K) :
    (satakeSpinorPoly S).eval x = satakeSpinorEval S x := by
  rw [satakeSpinorPoly_eq_prod_fin4, satakeSpinorEval, Fin.prod_univ_four, Fin.prod_univ_four]
  simp

/-- At $x = 0$, `satakeSpinorEval` evaluates to $1$. -/
@[scoped simp]
theorem satakeSpinorEval_zero {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) :
    satakeSpinorEval S 0 = 1 := by simp [satakeSpinorEval]

/-- Explicit coefficients of `satakeSpinorPoly` in degrees $0, 1, 3, 4$ prior to symplectic
normalization, expressed via `similitudeProd`. -/
theorem coeff_satakeSpinorPoly_outer {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) :
    (satakeSpinorPoly S).coeff 0 = 1 ∧
      (satakeSpinorPoly S).coeff 1 = -(S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2)) ∧
      (satakeSpinorPoly S).coeff 3 =
        -(similitudeProd S * (S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2))) ∧
      (satakeSpinorPoly S).coeff 4 = similitudeProd S ^ 2 := by
  have hexpand : satakeSpinorPoly S =
      1 - Polynomial.C (S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2)) * Polynomial.X +
        Polynomial.C (S.alpha0 ^ 2 * (S.alpha1 + S.alpha2 + 2 * S.alpha1 * S.alpha2 +
          S.alpha1 ^ 2 * S.alpha2 + S.alpha1 * S.alpha2 ^ 2)) * Polynomial.X ^ 2 -
        Polynomial.C (similitudeProd S * (S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2))) *
          Polynomial.X ^ 3 + Polynomial.C (similitudeProd S ^ 2) * Polynomial.X ^ 4 := by
    unfold satakeSpinorPoly similitudeProd
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  rw [hexpand]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_quartic]
    simp
  · rw [coeff_quartic]
    simp
  · rw [coeff_quartic]
    simp
  · rw [coeff_quartic]
    simp

/-! ### Andrianov's spherical Hecke relation and hyperoctahedral $W(\mathrm{GSp}_4)$ symmetry -/

/-- Spherical Satake-to-Hecke map sending $(\alpha_0, \alpha_1, \alpha_2)$ to the genus-2 Hecke
eigenpair $\lambda(p) = \alpha_0(1 + \alpha_1)(1 + \alpha_2)$ and
$\lambda(p^2) = \alpha_0^2\bigl((1 + \alpha_1 + \alpha_1^2)(1 + \alpha_2 + \alpha_2^2)
+ \alpha_1 \alpha_2\bigr) - p^{2k - 4}$. -/
def eigenpairOfSatake {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) : SiegelHeckeEigenpair K
    where
  lamP := S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2)
  lamP2 := S.alpha0 ^ 2 * ((1 + S.alpha1 + S.alpha1 ^ 2) * (1 + S.alpha2 + S.alpha2 ^ 2) +
    S.alpha1 * S.alpha2) - (S.primeBase : K) ^ (2 * S.weight - 4)
  weight := S.weight
  primeBase := S.primeBase

/-- First hyperoctahedral Weyl generator $(\alpha_0, \alpha_1, \alpha_2) \mapsto
(\alpha_0, \alpha_2, \alpha_1)$ swapping the two short spinor roots. -/
def weylSwap12 {K : Type*} (S : SpinorSatakeRoot K) : SpinorSatakeRoot K :=
  { alpha0 := S.alpha0, alpha1 := S.alpha2, alpha2 := S.alpha1,
    weight := S.weight, primeBase := S.primeBase }

/-- Second hyperoctahedral Weyl generator $(\alpha_0, \alpha_1, \alpha_2) \mapsto
(\alpha_0 \alpha_1, \alpha_1^{-1}, \alpha_2)$ reflecting along the first symplectic root. -/
def weylReflect1 {K : Type*} [Field K] (S : SpinorSatakeRoot K) : SpinorSatakeRoot K :=
  { alpha0 := S.alpha0 * S.alpha1, alpha1 := S.alpha1⁻¹, alpha2 := S.alpha2,
    weight := S.weight, primeBase := S.primeBase }

/-- Conjugate hyperoctahedral Weyl reflection $(\alpha_0, \alpha_1, \alpha_2) \mapsto
(\alpha_0 \alpha_2, \alpha_1, \alpha_2^{-1})$ along the second symplectic root. -/
def weylReflect2 {K : Type*} [Field K] (S : SpinorSatakeRoot K) : SpinorSatakeRoot K :=
  { alpha0 := S.alpha0 * S.alpha2, alpha1 := S.alpha1, alpha2 := S.alpha2⁻¹,
    weight := S.weight, primeBase := S.primeBase }

/-- Exact algebraic cancellation of the $-p^{2k - 4}$ correction term in the degree-2 coefficient
of `eigenpairOfSatake`, matching the second elementary symmetric polynomial of `spinorRootVec`. -/
theorem andrianovQuadCoeff_eigenpairOfSatake {K : Type*} [CommRing K]
    (S : SpinorSatakeRoot K) (_hk : 2 ≤ S.weight) :
    andrianovQuadCoeff (eigenpairOfSatake S) =
      S.alpha0 ^ 2 * (S.alpha1 + S.alpha2 + 2 * S.alpha1 * S.alpha2 +
        S.alpha1 ^ 2 * S.alpha2 + S.alpha1 * S.alpha2 ^ 2) := by
  unfold andrianovQuadCoeff eigenpairOfSatake
  dsimp only
  ring

/-- **Andrianov's Spherical Spinor Factorization Theorem** (Andrianov 1974, Theorem 1.3.2):
for every symplectically normalized Satake parameter $S$, the unfactored Hecke polynomial
`andrianovSpinorPoly (eigenpairOfSatake S)` coincides identically in $K[X]$ with the 4-factor
Satake polynomial `satakeSpinorPoly S`. -/
theorem andrianov_spinor_poly_eq_satake {K : Type*} [CommRing K]
    (S : SpinorSatakeRoot K) (hS : IsSymplecticNormalized S) :
    andrianovSpinorPoly (eigenpairOfSatake S) = satakeSpinorPoly S := by
  rcases hS with ⟨hk, _hp, hsim⟩
  have hp4 : (S.primeBase : K) ^ (4 * S.weight - 6) =
      ((S.primeBase : K) ^ (2 * S.weight - 3)) ^ 2 := by
    rw [show 4 * S.weight - 6 = (2 * S.weight - 3) * 2 by omega, pow_mul]
  unfold andrianovSpinorPoly satakeSpinorPoly
  rw [andrianovQuadCoeff_eigenpairOfSatake S hk]
  change 1 - Polynomial.C (S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2)) * Polynomial.X +
      Polynomial.C (S.alpha0 ^ 2 * (S.alpha1 + S.alpha2 + 2 * S.alpha1 * S.alpha2 +
        S.alpha1 ^ 2 * S.alpha2 + S.alpha1 * S.alpha2 ^ 2)) * Polynomial.X ^ 2 -
      Polynomial.C (S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2) *
        (S.primeBase : K) ^ (2 * S.weight - 3)) * Polynomial.X ^ 3 +
      Polynomial.C ((S.primeBase : K) ^ (4 * S.weight - 6)) * Polynomial.X ^ 4 = _
  rw [hp4, ← hsim]
  unfold similitudeProd
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- Scalar evaluation corollary of Andrianov's spinor factorization theorem. -/
theorem andrianovSpinorEval_eigenpairOfSatake {K : Type*} [CommRing K]
    (S : SpinorSatakeRoot K) (hS : IsSymplecticNormalized S) (x : K) :
    andrianovSpinorEval (eigenpairOfSatake S) x = satakeSpinorEval S x := by
  rw [← eval_andrianovSpinorPoly, andrianov_spinor_poly_eq_satake S hS, eval_satakeSpinorPoly]

/-- Euler-factor corollary expressing `spinorEulerFactor (eigenpairOfSatake S)` as the reciprocal
of the 4-fold Satake product whenever `satakeSpinorEval S x ≠ 0`. -/
theorem spinorEulerFactor_eigenpairOfSatake {K : Type*} [Field K]
    (S : SpinorSatakeRoot K) (hS : IsSymplecticNormalized S) (x : K)
    (hne : satakeSpinorEval S x ≠ 0) :
    spinorEulerFactor (eigenpairOfSatake S) x = (∏ i : Fin 4, (1 - spinorRootVec S i * x))⁻¹ ∧
      andrianovSpinorEval (eigenpairOfSatake S) x ≠ 0 := by
  have heq := andrianovSpinorEval_eigenpairOfSatake S hS x
  exact ⟨by rw [spinorEulerFactor, heq, satakeSpinorEval], heq ▸ hne⟩

/-- The coordinate transposition `weylSwap12` is a strict involution on `SpinorSatakeRoot`. -/
@[scoped simp]
theorem weylSwap12_involutive {K : Type*} (S : SpinorSatakeRoot K) :
    weylSwap12 (weylSwap12 S) = S := by
  cases S
  rfl

/-- The Weyl swap `weylSwap12` preserves `similitudeProd` and `IsSymplecticNormalized`. -/
theorem weylSwap12_preserves_similitude_and_norm {K : Type*} [CommRing K]
    (S : SpinorSatakeRoot K) :
    similitudeProd (weylSwap12 S) = similitudeProd S ∧
      (IsSymplecticNormalized (weylSwap12 S) ↔ IsSymplecticNormalized S) := by
  have hsim : similitudeProd (weylSwap12 S) = similitudeProd S := by
    unfold similitudeProd weylSwap12
    ring
  refine ⟨hsim, ?_⟩
  unfold IsSymplecticNormalized
  rw [hsim]
  rfl

/-- Both Hecke eigenvalues in `eigenpairOfSatake` and the Satake spinor polynomial
`satakeSpinorPoly` are invariant under `weylSwap12`. -/
theorem weylSwap12_invariance {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) :
    eigenpairOfSatake (weylSwap12 S) = eigenpairOfSatake S ∧
      satakeSpinorPoly (weylSwap12 S) = satakeSpinorPoly S := by
  refine ⟨?_, ?_⟩
  · unfold eigenpairOfSatake weylSwap12
    congr 1
    · ring
    · ring
  · unfold satakeSpinorPoly weylSwap12
    simp only [map_mul]
    ring

/-- When $\alpha_1 \ne 0$, the symplectic reflection `weylReflect1` is an involution. -/
theorem weylReflect1_involutive {K : Type*} [Field K] (S : SpinorSatakeRoot K)
    (ha1 : S.alpha1 ≠ 0) : weylReflect1 (weylReflect1 S) = S := by
  cases S with
  | mk a0 a1 a2 k p =>
    unfold weylReflect1
    congr 1
    · rw [mul_assoc, mul_inv_cancel₀ ha1, mul_one]
    · exact inv_inv a1

/-- When $\alpha_1 \ne 0$, `weylReflect1` preserves `similitudeProd` and
`IsSymplecticNormalized`. -/
theorem weylReflect1_preserves_similitude_and_norm {K : Type*} [Field K]
    (S : SpinorSatakeRoot K) (ha1 : S.alpha1 ≠ 0) :
    similitudeProd (weylReflect1 S) = similitudeProd S ∧
      (IsSymplecticNormalized (weylReflect1 S) ↔ IsSymplecticNormalized S) := by
  have hsim : similitudeProd (weylReflect1 S) = similitudeProd S := by
    unfold similitudeProd weylReflect1
    field_simp [ha1]
  refine ⟨hsim, ?_⟩
  unfold IsSymplecticNormalized
  rw [hsim]
  rfl

/-- When $\alpha_1 \ne 0$, the symplectic reflection `weylReflect1` preserves both
`eigenpairOfSatake` and `satakeSpinorPoly`. -/
theorem weylReflect1_invariance {K : Type*} [Field K] (S : SpinorSatakeRoot K)
    (ha1 : S.alpha1 ≠ 0) :
    eigenpairOfSatake (weylReflect1 S) = eigenpairOfSatake S ∧
      satakeSpinorPoly (weylReflect1 S) = satakeSpinorPoly S := by
  refine ⟨?_, ?_⟩
  · unfold eigenpairOfSatake weylReflect1
    dsimp only
    congr 1
    · field_simp [ha1]
      ring
    · field_simp [ha1]
      ring
  · have h1 : S.alpha0 * S.alpha1 * S.alpha1⁻¹ = S.alpha0 := by
      rw [mul_assoc, mul_inv_cancel₀ ha1, mul_one]
    unfold satakeSpinorPoly weylReflect1
    dsimp only
    rw [h1]
    ring

/-- Conjugate Weyl reflection `weylReflect2` agrees with `weylSwap12 ∘ weylReflect1 ∘ weylSwap12`
and preserves both `eigenpairOfSatake` and `satakeSpinorPoly` when $\alpha_2 \ne 0$. -/
theorem weylReflect2_invariance {K : Type*} [Field K] (S : SpinorSatakeRoot K)
    (ha2 : S.alpha2 ≠ 0) :
    weylReflect2 S = weylSwap12 (weylReflect1 (weylSwap12 S)) ∧
      eigenpairOfSatake (weylReflect2 S) = eigenpairOfSatake S ∧
      satakeSpinorPoly (weylReflect2 S) = satakeSpinorPoly S := by
  have hconj : weylReflect2 S = weylSwap12 (weylReflect1 (weylSwap12 S)) := by
    cases S
    rfl
  have href := weylReflect1_invariance (weylSwap12 S) ha2
  have hswA := weylSwap12_invariance (weylReflect1 (weylSwap12 S))
  have hswB := weylSwap12_invariance S
  refine ⟨hconj, ?_, ?_⟩
  · rw [hconj, hswA.1, href.1, hswB.1]
  · rw [hconj, hswA.2, href.2, hswB.2]

/-! ### Symplectic reciprocal duality and local functional equation -/

/-- Exact symplectic coefficient duality $Q_{F, p}[3] = p^{2k - 3} Q_{F, p}[1]$ and
$Q_{F, p}[4] = p^{4k - 6} Q_{F, p}[0]$ of `andrianovSpinorPoly` for weight $k \ge 2$. -/
theorem andrianovSpinorPoly_coeff_duality {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) (hk : 2 ≤ E.weight) :
    (andrianovSpinorPoly E).coeff 3 =
        (E.primeBase : K) ^ (2 * E.weight - 3) * (andrianovSpinorPoly E).coeff 1 ∧
      (andrianovSpinorPoly E).coeff 4 =
        (E.primeBase : K) ^ (4 * E.weight - 6) * (andrianovSpinorPoly E).coeff 0 := by
  rw [coeff_andrianovSpinorPoly_zero, coeff_andrianovSpinorPoly_one,
    coeff_andrianovSpinorPoly_three E hk, coeff_andrianovSpinorPoly_four E hk]
  exact ⟨by ring, by ring⟩

/-- **Local Symplectic Reciprocal Functional Equation**: over any field $K$, for weight $k \ge 2$,
$(p : K) \ne 0$, and $x \ne 0$,
$p^{4k - 6} x^4 Q_{F, p}\bigl((p^{2k - 3} x)^{-1}\bigr) = Q_{F, p}(x)$. -/
theorem andrianovSpinorEval_reciprocal_symm {K : Type*} [Field K]
    (E : SiegelHeckeEigenpair K) (hk : 2 ≤ E.weight)
    (hp : (E.primeBase : K) ≠ 0) (x : K) (hx : x ≠ 0) :
    (E.primeBase : K) ^ (4 * E.weight - 6) * x ^ 4 *
        andrianovSpinorEval E (((E.primeBase : K) ^ (2 * E.weight - 3) * x)⁻¹) =
      andrianovSpinorEval E x := by
  have hp2k3 : (E.primeBase : K) ^ (2 * E.weight - 3) ≠ 0 := pow_ne_zero _ hp
  unfold andrianovSpinorEval
  rw [show 4 * E.weight - 6 = (2 * E.weight - 3) * 2 by omega, pow_mul]
  field_simp [hp2k3, hx]
  ring

/-- Reciprocal functional equation for the local spinor Euler factor `spinorEulerFactor`. -/
theorem spinorEulerFactor_reciprocal_symm {K : Type*} [Field K]
    (E : SiegelHeckeEigenpair K) (hk : 2 ≤ E.weight) (hp : (E.primeBase : K) ≠ 0)
    (x : K) (hx : x ≠ 0) (hne : andrianovSpinorEval E x ≠ 0) :
    spinorEulerFactor E (((E.primeBase : K) ^ (2 * E.weight - 3) * x)⁻¹) =
      (E.primeBase : K) ^ (4 * E.weight - 6) * x ^ 4 * spinorEulerFactor E x := by
  have hrec := andrianovSpinorEval_reciprocal_symm E hk hp x hx
  have hne_inv :
      andrianovSpinorEval E (((E.primeBase : K) ^ (2 * E.weight - 3) * x)⁻¹) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hrec
    exact hne hrec.symm
  unfold spinorEulerFactor
  apply mul_right_cancel₀ hne_inv
  rw [inv_mul_cancel₀ hne_inv, mul_right_comm, hrec, mul_inv_cancel₀ hne]

/-! ### Andrianov's rational generating series and prime-power Hecke recurrence -/

private theorem coeff_mul_range {K : Type*} [CommRing K] (F G : PowerSeries K) (n : ℕ) :
    (PowerSeries.coeff n) (F * G) =
      ∑ i ∈ Finset.range (n + 1), (PowerSeries.coeff i) F * (PowerSeries.coeff (n - i)) G := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (PowerSeries.coeff i) F * (PowerSeries.coeff j) G) n

/-- Prime-power Hecke eigenvalue sequence $m \mapsto \lambda_F(p^m)$ generated by
$(\lambda_F(p), \lambda_F(p^2))$ via Andrianov's 5-term linear recurrence of order $4$. -/
def heckePrimePowerSeq {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) : ℕ → K
  | 0 => 1
  | 1 => E.lamP
  | 2 => E.lamP2
  | 3 => E.lamP * E.lamP2 - andrianovQuadCoeff E * E.lamP +
      E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3)
  | m + 4 =>
      E.lamP * heckePrimePowerSeq E (m + 3) -
        andrianovQuadCoeff E * heckePrimePowerSeq E (m + 2) +
        E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3) * heckePrimePowerSeq E (m + 1) -
        (E.primeBase : K) ^ (4 * E.weight - 6) * heckePrimePowerSeq E m

/-- Formal generating power series $\sum_{m=0}^\infty \lambda_F(p^m) X^m \in K[[X]]$. -/
noncomputable def heckePrimePowerSeries {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) : PowerSeries K :=
  PowerSeries.mk (heckePrimePowerSeq E)

/-- Quadratic numerator $1 - p^{2k - 4} X^2 \in K[[X]]$ of Andrianov's rational spinor generating
series. -/
noncomputable def andrianovNumeratorSeries {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) : PowerSeries K :=
  1 - PowerSeries.monomial 2 ((E.primeBase : K) ^ (2 * E.weight - 4))

/-- Discrete Cauchy convolution $(f \star g)(n) = \sum_{a + b = n} f(a) g(b)$ of sequences on
$\mathbb{N}$. -/
def cauchySeqConv {K : Type*} [CommRing K] (f g : ℕ → K) (n : ℕ) : K :=
  ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2

/-- Complete homogeneous symmetric polynomial sequence $h_m(\beta_0, \beta_1, \beta_2, \beta_3)$
in the 4 spinor eigenvalues via iterated Cauchy convolution of geometric powers. -/
def completeSymSpinor {K : Type*} [CommRing K] (S : SpinorSatakeRoot K) : ℕ → K :=
  cauchySeqConv
    (cauchySeqConv (fun n => spinorRootVec S 0 ^ n) (fun n => spinorRootVec S 1 ^ n))
    (cauchySeqConv (fun n => spinorRootVec S 2 ^ n) (fun n => spinorRootVec S 3 ^ n))

/-- Initial values $\lambda_F(p^0) = 1$, $\lambda_F(p^1) = \lambda_F(p)$, and
$\lambda_F(p^2) = \lambda_F(p^2)$ of `heckePrimePowerSeq`. -/
@[scoped simp]
theorem heckePrimePowerSeq_init {K : Type*} [CommRing K] (E : SiegelHeckeEigenpair K) :
    heckePrimePowerSeq E 0 = 1 ∧ heckePrimePowerSeq E 1 = E.lamP ∧
      heckePrimePowerSeq E 2 = E.lamP2 := ⟨rfl, rfl, rfl⟩

/-- Cubic value and 4-step recurrence equation of `heckePrimePowerSeq` for weight $k \ge 2$. -/
theorem heckePrimePowerSeq_recurrence {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) (_hk : 2 ≤ E.weight) (m : ℕ) :
    heckePrimePowerSeq E 3 = E.lamP * E.lamP2 - andrianovQuadCoeff E * E.lamP +
        E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3) ∧
      heckePrimePowerSeq E (m + 4) = E.lamP * heckePrimePowerSeq E (m + 3) -
        andrianovQuadCoeff E * heckePrimePowerSeq E (m + 2) +
        E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3) * heckePrimePowerSeq E (m + 1) -
        (E.primeBase : K) ^ (4 * E.weight - 6) * heckePrimePowerSeq E m := ⟨rfl, rfl⟩

/-- **Andrianov's Rational Generating Series Identity** in `PowerSeries K`:
$Q_{F, p}(X) \cdot \sum_{m=0}^\infty \lambda_F(p^m) X^m = 1 - p^{2k - 4} X^2$. -/
theorem andrianov_hecke_powerSeries_mul {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) (hk : 2 ≤ E.weight) :
    Polynomial.toPowerSeries (andrianovSpinorPoly E) *
        PowerSeries.mk (heckePrimePowerSeq E) =
      1 - PowerSeries.monomial 2 ((E.primeBase : K) ^ (2 * E.weight - 4)) := by
  ext n
  rw [coeff_mul_range, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_monomial]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h20 : (2 : ℕ) ≠ 0 := by decide
    simp only [h20, ↓reduceIte]
    rw [coeff_andrianovSpinorPoly_zero, coeff_andrianovSpinorPoly_one,
      coeff_andrianovSpinorPoly_two E hk]
    change 1 * E.lamP2 + -E.lamP * E.lamP + andrianovQuadCoeff E * 1 = _
    unfold andrianovQuadCoeff
    ring
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h30 : (3 : ℕ) ≠ 0 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [h30, h32, ↓reduceIte]
    rw [coeff_andrianovSpinorPoly_zero, coeff_andrianovSpinorPoly_one,
      coeff_andrianovSpinorPoly_two E hk, coeff_andrianovSpinorPoly_three E hk]
    change 1 * heckePrimePowerSeq E 3 + -E.lamP * E.lamP2 + andrianovQuadCoeff E * E.lamP +
      -(E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3)) * 1 = _
    rw [(heckePrimePowerSeq_recurrence E hk 0).1]
    ring
  · have hm0 : m + 4 ≠ 0 := by omega
    have hm2 : m + 4 ≠ 2 := by omega
    simp only [hm0, hm2, ↓reduceIte, sub_zero]
    have hsplit : m + 4 + 1 = 5 + m := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range m, (andrianovSpinorPoly E).coeff (5 + x) *
        heckePrimePowerSeq E (m + 4 - (5 + x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x _hx
      have hgt : 4 < 5 + x := by omega
      rw [coeff_andrianovSpinorPoly_of_four_lt E hgt, zero_mul]
    rw [htail, add_zero]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      coeff_andrianovSpinorPoly_zero, coeff_andrianovSpinorPoly_one,
      coeff_andrianovSpinorPoly_two E hk, coeff_andrianovSpinorPoly_three E hk,
      coeff_andrianovSpinorPoly_four E hk]
    rw [Nat.sub_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega,
      (heckePrimePowerSeq_recurrence E hk m).2]
    ring

/-- Named power-series formulation of Andrianov's generating identity, together with its unique
characterization of `heckePrimePowerSeries`. -/
theorem heckePrimePowerSeries_mul_and_unique {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) (hk : 2 ≤ E.weight) (F : PowerSeries K) :
    Polynomial.toPowerSeries (andrianovSpinorPoly E) * heckePrimePowerSeries E =
        andrianovNumeratorSeries E ∧
      (Polynomial.toPowerSeries (andrianovSpinorPoly E) * F = andrianovNumeratorSeries E →
        F = heckePrimePowerSeries E) := by
  have hid := andrianov_hecke_powerSeries_mul E hk
  refine ⟨hid, fun hF => ?_⟩
  have hFG := hF.trans hid.symm
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congr_arg (PowerSeries.coeff n) hFG
    rw [coeff_mul_range, coeff_mul_range, Finset.sum_range_succ', Finset.sum_range_succ'] at hc
    have hrest : ∑ k ∈ Finset.range n,
          (PowerSeries.coeff (k + 1)) (Polynomial.toPowerSeries (andrianovSpinorPoly E)) *
            (PowerSeries.coeff (n - (k + 1))) F =
        ∑ k ∈ Finset.range n,
          (PowerSeries.coeff (k + 1)) (Polynomial.toPowerSeries (andrianovSpinorPoly E)) *
            (PowerSeries.coeff (n - (k + 1))) (heckePrimePowerSeries E) := by
      refine Finset.sum_congr rfl fun k hk_mem => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk_mem
      rw [ih (n - (k + 1)) (by omega)]
    rw [hrest] at hc
    have hc0 := add_left_cancel hc
    rw [Nat.sub_zero, Polynomial.coeff_coe, coeff_andrianovSpinorPoly_zero, one_mul,
      one_mul] at hc0
    exact hc0

/-- Formal power series of the discrete Cauchy convolution `cauchySeqConv f g` equals the product
of the formal power series of $f$ and $g$. -/
theorem powerSeries_mk_cauchySeqConv {K : Type*} [CommRing K] (f g : ℕ → K) :
    PowerSeries.mk (cauchySeqConv f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  simp [cauchySeqConv, PowerSeries.coeff_mul]

private theorem coeff_linear {K : Type*} [CommRing K] (r : K) (n : ℕ) :
    (1 - Polynomial.C r * Polynomial.X).coeff n =
      (if n = 0 then 1 else 0) - (if 1 = n then r else 0) := by
  simp [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]

private theorem powerSeries_linear_mul_geom {K : Type*} [CommRing K] (r : K) :
    Polynomial.toPowerSeries (1 - Polynomial.C r * Polynomial.X) *
        PowerSeries.mk (fun n => r ^ n) = 1 := by
  ext n
  rw [coeff_mul_range, PowerSeries.coeff_one]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rcases n with _ | m
  · simp [Polynomial.coeff_one]
  · have hm0 : m + 1 ≠ 0 := by omega
    simp only [hm0, ↓reduceIte]
    rw [show m + 1 + 1 = 2 + m by omega, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range m,
        (1 - Polynomial.C r * Polynomial.X).coeff (2 + x) * r ^ (m + 1 - (2 + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _hx => ?_
      have h1 : 1 ≠ 2 + x := by omega
      rw [coeff_linear]
      simp [h1]
    rw [htail, add_zero]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [Nat.sub_zero, Nat.add_sub_cancel, coeff_linear, coeff_linear]
    have h01 : (1 : ℕ) ≠ 0 := by decide
    simp only [h01, ↓reduceIte]
    rw [pow_succ]
    ring

private theorem toPowerSeries_mul {K : Type*} [CommRing K] (P Q : Polynomial K) :
    Polynomial.toPowerSeries (P * Q) =
      Polynomial.toPowerSeries P * Polynomial.toPowerSeries Q := by
  ext n
  simp [PowerSeries.coeff_mul]

private theorem mul_four_inv_pairs {R : Type*} [CommSemiring R] {a0 a1 a2 a3 b0 b1 b2 b3 : R}
    (h0 : a0 * b0 = 1) (h1 : a1 * b1 = 1) (h2 : a2 * b2 = 1) (h3 : a3 * b3 = 1) :
    (a0 * a1 * a2 * a3) * ((b0 * b1) * (b2 * b3)) = 1 := by
  calc (a0 * a1 * a2 * a3) * ((b0 * b1) * (b2 * b3))
      = (a0 * b0) * (a1 * b1) * (a2 * b2) * (a3 * b3) := by ring
    _ = 1 * 1 * 1 * 1 := by rw [h0, h1, h2, h3]
    _ = 1 := by ring

/-- In `PowerSeries K`, the 4-fold Cauchy convolution `completeSymSpinor S` is the exact
multiplicative inverse of `satakeSpinorPoly S`. -/
theorem powerSeries_satakeSpinorPoly_mul_completeSymSpinor {K : Type*} [CommRing K]
    (S : SpinorSatakeRoot K) :
    Polynomial.toPowerSeries (satakeSpinorPoly S) * PowerSeries.mk (completeSymSpinor S) = 1 := by
  unfold completeSymSpinor
  rw [powerSeries_mk_cauchySeqConv, powerSeries_mk_cauchySeqConv, powerSeries_mk_cauchySeqConv,
    satakeSpinorPoly_eq_prod_fin4, Fin.prod_univ_four, toPowerSeries_mul, toPowerSeries_mul,
    toPowerSeries_mul]
  exact mul_four_inv_pairs (powerSeries_linear_mul_geom (spinorRootVec S 0))
    (powerSeries_linear_mul_geom (spinorRootVec S 1))
    (powerSeries_linear_mul_geom (spinorRootVec S 2))
    (powerSeries_linear_mul_geom (spinorRootVec S 3))

/-- Under `IsSymplecticNormalized`, the prime-power Hecke eigenvalues $\lambda_F(p^m)$ equal
$h_m(\beta) - p^{2k - 4} h_{m - 2}(\beta)$ for all $m \ge 2$ (and $h_m(\beta)$ for $m < 2$). -/
theorem heckePrimePowerSeq_eq_completeSymSpinor {K : Type*} [CommRing K]
    (S : SpinorSatakeRoot K) (hS : IsSymplecticNormalized S) :
    heckePrimePowerSeq (eigenpairOfSatake S) 0 = completeSymSpinor S 0 ∧
      heckePrimePowerSeq (eigenpairOfSatake S) 1 = completeSymSpinor S 1 ∧
      ∀ m : ℕ, 2 ≤ m →
        heckePrimePowerSeq (eigenpairOfSatake S) m =
          completeSymSpinor S m -
            (S.primeBase : K) ^ (2 * S.weight - 4) * completeSymSpinor S (m - 2) := by
  have hprod : Polynomial.toPowerSeries (andrianovSpinorPoly (eigenpairOfSatake S)) *
      (PowerSeries.mk (completeSymSpinor S) * andrianovNumeratorSeries (eigenpairOfSatake S)) =
      andrianovNumeratorSeries (eigenpairOfSatake S) := by
    rw [andrianov_spinor_poly_eq_satake S hS, ← mul_assoc,
      powerSeries_satakeSpinorPoly_mul_completeSymSpinor S, one_mul]
  have hF := (heckePrimePowerSeries_mul_and_unique (eigenpairOfSatake S) hS.1
    (PowerSeries.mk (completeSymSpinor S) * andrianovNumeratorSeries (eigenpairOfSatake S))).2 hprod
  have hcoeff : ∀ n : ℕ, heckePrimePowerSeq (eigenpairOfSatake S) n =
      (PowerSeries.coeff n) (PowerSeries.mk (completeSymSpinor S) *
        andrianovNumeratorSeries (eigenpairOfSatake S)) :=
    fun n => by simpa [heckePrimePowerSeries] using congr_arg (PowerSeries.coeff n) hF.symm
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · rw [hcoeff 0, andrianovNumeratorSeries, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
      coeff_mul_range]
    simp [PowerSeries.coeff_monomial]
  · rw [hcoeff 1, andrianovNumeratorSeries, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
      coeff_mul_range, Finset.sum_range_succ]
    simp [PowerSeries.coeff_monomial]
  · rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
    rw [hcoeff (2 + d), andrianovNumeratorSeries, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
      mul_comm (PowerSeries.mk (completeSymSpinor S)), coeff_mul_range,
      show 2 + d + 1 = 3 + d by omega, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range d,
        (PowerSeries.coeff (3 + x)) (PowerSeries.monomial 2
          (((eigenpairOfSatake S).primeBase : K) ^ (2 * (eigenpairOfSatake S).weight - 4))) *
          (PowerSeries.coeff (2 + d - (3 + x))) (PowerSeries.mk (completeSymSpinor S)) = 0 := by
      refine Finset.sum_eq_zero fun x _hx => ?_
      have hne2 : 3 + x ≠ 2 := by omega
      simp [PowerSeries.coeff_monomial, hne2]
    rw [htail, add_zero]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      PowerSeries.coeff_monomial, PowerSeries.coeff_mk, ↓reduceIte]
    have h02 : (0 : ℕ) ≠ 2 := by decide
    have h12 : (1 : ℕ) ≠ 2 := by decide
    simp only [h02, h12, ↓reduceIte, zero_mul, add_zero, zero_add, Nat.add_sub_cancel_left]
    rfl

/-! ### Saito-Kurokawa and Siegel Eisenstein factorizations -/

/-- Genus-2 Siegel Hecke eigenpair attached to the Saito-Kurokawa (Maass) lift of an elliptic
cusp eigenform $f \in S_{2k - 2}(\mathrm{SL}_2(\mathbb{Z}))$ with $T_p$-eigenvalue $a_p$. -/
def saitoKurokawaEigenpair {K : Type*} [CommRing K] (aP : K) (k p : ℕ) : SiegelHeckeEigenpair K :=
  { lamP := aP + (p : K) ^ (k - 1) + (p : K) ^ (k - 2),
    lamP2 := aP ^ 2 + aP * ((p : K) ^ (k - 1) + (p : K) ^ (k - 2)) + (p : K) ^ (2 * k - 2),
    weight := k, primeBase := p }

/-- Satake parameter $(\alpha_0, \alpha_1, \alpha_2) = (1, p^{k - 2}, p^{k - 1})$ of the genus-2
Siegel Eisenstein series $E_k^{(2)}$ of weight $k \ge 2$ at prime $p$. -/
def siegelEisensteinSatake {K : Type*} [CommRing K] (k p : ℕ) : SpinorSatakeRoot K :=
  { alpha0 := 1, alpha1 := (p : K) ^ (k - 2), alpha2 := (p : K) ^ (k - 1),
    weight := k, primeBase := p }

/-- **Saito-Kurokawa Spinor Polynomial Factorization**: for weight $k \ge 2$, the degree-4
Andrianov spinor polynomial of `saitoKurokawaEigenpair aP k p` splits into the two shifted Riemann
zeta factors $(1 - p^{k - 1} X)(1 - p^{k - 2} X)$ times the degree-2 elliptic Hecke polynomial
$(1 - a_p X + p^{2k - 3} X^2)$. -/
theorem andrianovSpinorPoly_saitoKurokawa {K : Type*} [CommRing K]
    (aP : K) (k p : ℕ) (hk : 2 ≤ k) :
    andrianovSpinorPoly (saitoKurokawaEigenpair aP k p) =
      (1 - Polynomial.C ((p : K) ^ (k - 1)) * Polynomial.X) *
        (1 - Polynomial.C ((p : K) ^ (k - 2)) * Polynomial.X) *
        (1 - Polynomial.C aP * Polynomial.X +
          Polynomial.C ((p : K) ^ (2 * k - 3)) * Polynomial.X ^ 2) := by
  unfold andrianovSpinorPoly andrianovQuadCoeff saitoKurokawaEigenpair
  dsimp only
  rw [show 2 * k - 4 = (k - 2) * 2 by omega, show 2 * k - 2 = (k - 1) * 2 by omega,
    show 2 * k - 3 = (k - 1) + (k - 2) by omega,
    show 4 * k - 6 = (k - 1) * 2 + (k - 2) * 2 by omega, pow_add, pow_add, pow_mul, pow_mul]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

/-- Scalar evaluation corollary for the Saito-Kurokawa spinor polynomial at any $x \in K$. -/
theorem andrianovSpinorEval_saitoKurokawa {K : Type*} [CommRing K]
    (aP : K) (k p : ℕ) (hk : 2 ≤ k) (x : K) :
    andrianovSpinorEval (saitoKurokawaEigenpair aP k p) x =
      (1 - (p : K) ^ (k - 1) * x) * (1 - (p : K) ^ (k - 2) * x) *
        (1 - aP * x + (p : K) ^ (2 * k - 3) * x ^ 2) := by
  rw [← eval_andrianovSpinorPoly, andrianovSpinorPoly_saitoKurokawa aP k p hk]
  simp

/-- The Siegel Eisenstein Satake parameter `siegelEisensteinSatake k p` satisfies
`IsSymplecticNormalized` for all $k \ge 2$ and $p \ge 2$. -/
theorem isSymplecticNormalized_siegelEisensteinSatake {K : Type*} [CommRing K]
    (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    IsSymplecticNormalized (siegelEisensteinSatake (K := K) k p) := by
  refine ⟨hk, hp, ?_⟩
  unfold similitudeProd siegelEisensteinSatake
  dsimp only
  rw [one_pow, one_mul, ← pow_add, show (k - 2) + (k - 1) = 2 * k - 3 by omega]

/-- **Siegel Eisenstein Spinor Factorization** and compatibility with `saitoKurokawaEigenpair`:
for $k \ge 2$ and $p \ge 2$, the spinor polynomial of $E_k^{(2)}$ splits completely into four
linear zeta factors $(1 - X)(1 - p^{k - 2} X)(1 - p^{k - 1} X)(1 - p^{2k - 3} X)$ and specializes
`saitoKurokawaEigenpair` at $a_p = 1 + p^{2k - 3}$. -/
theorem andrianovSpinorPoly_siegelEisenstein {K : Type*} [CommRing K]
    (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    eigenpairOfSatake (siegelEisensteinSatake (K := K) k p) =
        saitoKurokawaEigenpair (1 + (p : K) ^ (2 * k - 3)) k p ∧
      andrianovSpinorPoly (eigenpairOfSatake (siegelEisensteinSatake (K := K) k p)) =
        (1 - Polynomial.X) * (1 - Polynomial.C ((p : K) ^ (k - 2)) * Polynomial.X) *
          (1 - Polynomial.C ((p : K) ^ (k - 1)) * Polynomial.X) *
          (1 - Polynomial.C ((p : K) ^ (2 * k - 3)) * Polynomial.X) := by
  have hnorm := isSymplecticNormalized_siegelEisensteinSatake (K := K) k p hk hp
  refine ⟨?_, ?_⟩
  · unfold eigenpairOfSatake siegelEisensteinSatake saitoKurokawaEigenpair
    dsimp only
    congr 1
    · rw [show 2 * k - 3 = (k - 1) + (k - 2) by omega, pow_add]
      ring
    · rw [show 2 * k - 4 = (k - 2) * 2 by omega, show 2 * k - 2 = (k - 1) * 2 by omega,
        show 2 * k - 3 = (k - 1) + (k - 2) by omega, pow_add, pow_mul, pow_mul]
      ring
  · rw [andrianov_spinor_poly_eq_satake _ hnorm]
    unfold satakeSpinorPoly siegelEisensteinSatake
    dsimp only
    simp only [map_one, one_mul]
    rw [← pow_add, show (k - 2) + (k - 1) = 2 * k - 3 by omega]

/-! ### Real-analytic Ramanujan-Weissauer convergence over $\mathbb{R}$ -/

/-- Ramanujan-Weissauer temperedness predicate for real Satake roots: $k \ge 2$, $p \ge 2$, and
every spinor eigenvalue $\beta_i$ satisfies $|\beta_i| \le p^{k - 3/2}$. -/
def IsRamanujanTempered (S : SpinorSatakeRoot ℝ) : Prop :=
  2 ≤ S.weight ∧ 2 ≤ S.primeBase ∧
    ∀ i : Fin 4, |spinorRootVec S i| ≤ (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2)

/-- Real Dirichlet uniformizer $p^{-s} \in \mathbb{R}$ at prime base $p$ and real variable $s$. -/
noncomputable def dirichletParam (p : ℕ) (s : ℝ) : ℝ := (p : ℝ) ^ (-s)

/-- Local spinor $L$-factor $Q_{F, p}(p^{-s})^{-1}$ on the real $s$-line. -/
noncomputable def localSpinorLFactor (E : SiegelHeckeEigenpair ℝ) (s : ℝ) : ℝ :=
  spinorEulerFactor E (dirichletParam E.primeBase s)

/-- Boundary-tempered real Satake family $(p^{k - 3/2}, -1, -1)$ at weight $k$ and prime $p$. -/
noncomputable def temperedSignSatake (k p : ℕ) : SpinorSatakeRoot ℝ :=
  { alpha0 := (p : ℝ) ^ ((k : ℝ) - 3 / 2), alpha1 := -1, alpha2 := -1,
    weight := k, primeBase := p }

/-- Closed real Satake witness with pairwise distinct coordinates $(4, 2, 3, 6, 5)$ satisfying
`IsRamanujanTempered`. -/
def temperedGroundSatakeK6P5 : SpinorSatakeRoot ℝ :=
  { alpha0 := 4, alpha1 := 2, alpha2 := 3, weight := 6, primeBase := 5 }

/-- Ground verification that `temperedGroundSatakeK6P5` satisfies `IsRamanujanTempered`. -/
theorem isRamanujanTempered_temperedGroundSatakeK6P5 :
    IsRamanujanTempered temperedGroundSatakeK6P5 := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  have hpow : (625 : ℝ) ≤
      (temperedGroundSatakeK6P5.primeBase : ℝ) ^
        ((temperedGroundSatakeK6P5.weight : ℝ) - 3 / 2) := by
    dsimp only [temperedGroundSatakeK6P5]
    push_cast
    have h625 : (625 : ℝ) = (5 : ℝ) ^ ((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_num
    rw [h625]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine le_trans ?_ hpow
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · change |(4 : ℝ)| ≤ 625
    norm_num
  · change |(4 : ℝ) * 2| ≤ 625
    norm_num
  · change |(4 : ℝ) * 3| ≤ 625
    norm_num
  · change |(4 : ℝ) * 2 * 3| ≤ 625
    norm_num
  · omega

/-- Joint inhabitation of `IsSymplecticNormalized` and `IsRamanujanTempered` for every $k \ge 2$
and $p \ge 2$ via `temperedSignSatake k p`. -/
theorem isSymplectic_and_tempered_temperedSignSatake (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    IsSymplecticNormalized (temperedSignSatake k p) ∧
      IsRamanujanTempered (temperedSignSatake k p) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hr : 0 < (p : ℝ) ^ ((k : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hp0 _
  refine ⟨⟨hk, hp, ?_⟩, ⟨hk, hp, fun i => ?_⟩⟩
  · unfold similitudeProd temperedSignSatake
    dsimp only
    have hsq : ((p : ℝ) ^ ((k : ℝ) - 3 / 2)) ^ 2 * (-1) * (-1) =
        (p : ℝ) ^ ((k : ℝ) - 3 / 2) * (p : ℝ) ^ ((k : ℝ) - 3 / 2) := by ring
    have hexp : ((k : ℝ) - 3 / 2) + ((k : ℝ) - 3 / 2) = ((2 * k - 3 : ℕ) : ℝ) := by
      have h3 : 3 ≤ 2 * k := by omega
      rw [Nat.cast_sub h3]
      push_cast
      ring
    rw [hsq, ← Real.rpow_add hp0, hexp, Real.rpow_natCast]
  · fin_cases i
    · simp [spinorRootVec, temperedSignSatake, abs_of_pos hr]
    · simp [spinorRootVec, temperedSignSatake, abs_of_pos hr]
    · simp [spinorRootVec, temperedSignSatake, abs_of_pos hr]
    · simp [spinorRootVec, temperedSignSatake, abs_of_pos hr]

/-- Strict contraction $|\beta_i \cdot p^{-s}| \le p^{k - 3/2 - s} < 1$ on the Ramanujan
half-plane $s > k - 3/2$ (and a fortiori on $s > k - 1/2$). -/
theorem abs_spinorRoot_mul_dirichletParam_lt_one
    (S : SpinorSatakeRoot ℝ) (hTemp : IsRamanujanTempered S)
    (s : ℝ) (hs : (S.weight : ℝ) - 3 / 2 < s) (i : Fin 4) :
    |spinorRootVec S i * dirichletParam S.primeBase s| ≤
        (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 - s) ∧
      (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 - s) < 1 := by
  rcases hTemp with ⟨_hk, hp, hbound⟩
  have hp2 : (2 : ℝ) ≤ (S.primeBase : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < (S.primeBase : ℝ) := by linarith
  have hp0 : (0 : ℝ) < (S.primeBase : ℝ) := by linarith
  have hrpos : 0 < dirichletParam S.primeBase s := Real.rpow_pos_of_pos hp0 (-s)
  have hle : |spinorRootVec S i * dirichletParam S.primeBase s| ≤
      (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 - s) := by
    rw [abs_mul, abs_of_pos hrpos]
    calc
      |spinorRootVec S i| * dirichletParam S.primeBase s
        ≤ (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2) * (S.primeBase : ℝ) ^ (-s) :=
          mul_le_mul_of_nonneg_right (hbound i) (le_of_lt hrpos)
      _ = (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 + (-s)) := by rw [← Real.rpow_add hp0]
      _ = (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 - s) := by ring_nf
  refine ⟨hle, ?_⟩
  apply Real.rpow_lt_one_of_one_lt_of_neg hp1
  linarith

private theorem four_factor_pinch {u v a0 a1 a2 a3 : ℝ} (hu : 0 ≤ u)
    (h0 : u ≤ a0 ∧ a0 ≤ v) (h1 : u ≤ a1 ∧ a1 ≤ v)
    (h2 : u ≤ a2 ∧ a2 ≤ v) (h3 : u ≤ a3 ∧ a3 ≤ v) :
    u ^ 4 ≤ a0 * a1 * a2 * a3 ∧ a0 * a1 * a2 * a3 ≤ v ^ 4 := by
  have ha0 : 0 ≤ a0 := le_trans hu h0.1
  have ha1 : 0 ≤ a1 := le_trans hu h1.1
  have ha2 : 0 ≤ a2 := le_trans hu h2.1
  have ha3 : 0 ≤ a3 := le_trans hu h3.1
  have hv : 0 ≤ v := le_trans ha0 h0.2
  have hl01 := mul_le_mul h0.1 h1.1 hu ha0
  have hl23 := mul_le_mul h2.1 h3.1 hu ha2
  have hu01 := mul_le_mul h0.2 h1.2 ha1 hv
  have hu23 := mul_le_mul h2.2 h3.2 ha3 hv
  refine ⟨?_, ?_⟩
  · calc u ^ 4 = (u * u) * (u * u) := by ring
      _ ≤ (a0 * a1) * (a2 * a3) := mul_le_mul hl01 hl23 (mul_nonneg hu hu) (mul_nonneg ha0 ha1)
      _ = a0 * a1 * a2 * a3 := by ring
  · calc a0 * a1 * a2 * a3 = (a0 * a1) * (a2 * a3) := by ring
      _ ≤ (v * v) * (v * v) := mul_le_mul hu01 hu23 (mul_nonneg ha2 ha3) (mul_nonneg hv hv)
      _ = v ^ 4 := by ring

/-- Strict positivity and two-sided archimedean pinch bounds for `andrianovSpinorEval` and
`localSpinorLFactor` on $s > k - 3/2$ under `IsSymplecticNormalized` and `IsRamanujanTempered`. -/
theorem localSpinorLFactor_pos_and_bounds
    (S : SpinorSatakeRoot ℝ) (hNorm : IsSymplecticNormalized S)
    (hTemp : IsRamanujanTempered S) (s : ℝ) (hs : (S.weight : ℝ) - 3 / 2 < s) :
    0 < andrianovSpinorEval (eigenpairOfSatake S) (dirichletParam S.primeBase s) ∧
      0 < localSpinorLFactor (eigenpairOfSatake S) s ∧
      (1 - (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 - s)) ^ 4 ≤
        andrianovSpinorEval (eigenpairOfSatake S) (dirichletParam S.primeBase s) ∧
      andrianovSpinorEval (eigenpairOfSatake S) (dirichletParam S.primeBase s) ≤
        (1 + (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 - s)) ^ 4 := by
  set r := (S.primeBase : ℝ) ^ ((S.weight : ℝ) - 3 / 2 - s)
  have hr_lt : r < 1 := (abs_spinorRoot_mul_dirichletParam_lt_one S hTemp s hs 0).2
  have h1mr_pos : 0 < 1 - r := by linarith
  have hfb : ∀ i : Fin 4, 1 - r ≤ 1 - spinorRootVec S i * dirichletParam S.primeBase s ∧
      1 - spinorRootVec S i * dirichletParam S.primeBase s ≤ 1 + r := by
    intro i
    have hlu := abs_le.mp (abs_spinorRoot_mul_dirichletParam_lt_one S hTemp s hs i).1
    exact ⟨by linarith, by linarith⟩
  have heval_eq : andrianovSpinorEval (eigenpairOfSatake S) (dirichletParam S.primeBase s) =
      (1 - spinorRootVec S 0 * dirichletParam S.primeBase s) *
        (1 - spinorRootVec S 1 * dirichletParam S.primeBase s) *
        (1 - spinorRootVec S 2 * dirichletParam S.primeBase s) *
        (1 - spinorRootVec S 3 * dirichletParam S.primeBase s) := by
    rw [andrianovSpinorEval_eigenpairOfSatake S hNorm, satakeSpinorEval, Fin.prod_univ_four]
  have hpinch := four_factor_pinch (le_of_lt h1mr_pos) (hfb 0) (hfb 1) (hfb 2) (hfb 3)
  rw [← heval_eq] at hpinch
  have heval_pos := lt_of_lt_of_le (pow_pos h1mr_pos 4) hpinch.1
  refine ⟨heval_pos, ?_, hpinch.1, hpinch.2⟩
  unfold localSpinorLFactor spinorEulerFactor eigenpairOfSatake
  dsimp only
  exact inv_pos.mpr heval_pos

/-- Geometric Euler summability and `HasSum` for each individual spinor eigenvalue on
$s > k - 3/2$. -/
theorem hasSum_and_summable_spinorRoot_geometric
    (S : SpinorSatakeRoot ℝ) (hTemp : IsRamanujanTempered S)
    (s : ℝ) (hs : (S.weight : ℝ) - 3 / 2 < s) (i : Fin 4) :
    Summable (fun n : ℕ => (spinorRootVec S i * dirichletParam S.primeBase s) ^ n) ∧
      HasSum (fun n : ℕ => (spinorRootVec S i * dirichletParam S.primeBase s) ^ n)
        (1 - spinorRootVec S i * dirichletParam S.primeBase s)⁻¹ := by
  have hb := abs_spinorRoot_mul_dirichletParam_lt_one S hTemp s hs i
  have hlt : |spinorRootVec S i * dirichletParam S.primeBase s| < 1 := lt_of_le_of_lt hb.1 hb.2
  exact ⟨summable_geometric_of_abs_lt_one hlt, hasSum_geometric_of_abs_lt_one hlt⟩

/-- Summability and 4-fold product of geometric `tsum` factors equaling `localSpinorLFactor` on
$s > k - 3/2$. -/
theorem prod_tsum_spinorRoot_eq_localSpinorLFactor
    (S : SpinorSatakeRoot ℝ) (hNorm : IsSymplecticNormalized S)
    (hTemp : IsRamanujanTempered S) (s : ℝ) (hs : (S.weight : ℝ) - 3 / 2 < s) :
    (∀ i : Fin 4,
        Summable (fun n : ℕ => (spinorRootVec S i * dirichletParam S.primeBase s) ^ n)) ∧
      (∏ i : Fin 4, ∑' n : ℕ, (spinorRootVec S i * dirichletParam S.primeBase s) ^ n) =
        localSpinorLFactor (eigenpairOfSatake S) s := by
  have hsum : ∀ i : Fin 4,
      Summable (fun n : ℕ => (spinorRootVec S i * dirichletParam S.primeBase s) ^ n) :=
    fun i => (hasSum_and_summable_spinorRoot_geometric S hTemp s hs i).1
  have htsum : ∀ i : Fin 4,
      (∑' n : ℕ, (spinorRootVec S i * dirichletParam S.primeBase s) ^ n) =
        (1 - spinorRootVec S i * dirichletParam S.primeBase s)⁻¹ :=
    fun i => (hasSum_and_summable_spinorRoot_geometric S hTemp s hs i).2.tsum_eq
  have heval_pos := (localSpinorLFactor_pos_and_bounds S hNorm hTemp s hs).1
  have hsat_ne : satakeSpinorEval S (dirichletParam S.primeBase s) ≠ 0 := by
    rw [← andrianovSpinorEval_eigenpairOfSatake S hNorm]
    exact ne_of_gt heval_pos
  have heuler :=
    (spinorEulerFactor_eigenpairOfSatake S hNorm (dirichletParam S.primeBase s) hsat_ne).1
  refine ⟨hsum, ?_⟩
  calc (∏ i : Fin 4, ∑' n : ℕ, (spinorRootVec S i * dirichletParam S.primeBase s) ^ n)
      = ∏ i : Fin 4, (1 - spinorRootVec S i * dirichletParam S.primeBase s)⁻¹ :=
          Finset.prod_congr rfl fun i _hi => htsum i
    _ = (∏ i : Fin 4, (1 - spinorRootVec S i * dirichletParam S.primeBase s))⁻¹ := by
          rw [Finset.prod_inv_distrib]
    _ = localSpinorLFactor (eigenpairOfSatake S) s := by
          unfold localSpinorLFactor eigenpairOfSatake at *
          exact heuler.symm

private theorem cauchySeqConv_scale_pow (f g : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    cauchySeqConv f g n * x ^ n =
      ∑ kl ∈ Finset.antidiagonal n, (f kl.1 * x ^ kl.1) * (g kl.2 * x ^ kl.2) := by
  unfold cauchySeqConv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro kl hkl
  have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [← hsum, pow_add]
  ring

/-- **Convergent Archimedean Andrianov Spinor Dirichlet Series Identity**: for every normalized,
Ramanujan-tempered Satake parameter $S$ over $\mathbb{R}$ and every $s > k - 3/2$, the prime-power
Hecke Dirichlet series $\sum_{m=0}^\infty \lambda_F(p^m) p^{-m s}$ is summable and converges to
$(1 - p^{2k - 4} p^{-2s}) Q_{F, p}(p^{-s})^{-1}$. -/
theorem summable_and_hasSum_heckePrimePower_dirichlet
    (S : SpinorSatakeRoot ℝ) (hNorm : IsSymplecticNormalized S)
    (hTemp : IsRamanujanTempered S) (s : ℝ) (hs : (S.weight : ℝ) - 3 / 2 < s) :
    Summable (fun m : ℕ =>
        heckePrimePowerSeq (eigenpairOfSatake S) m * (dirichletParam S.primeBase s) ^ m) ∧
      HasSum (fun m : ℕ =>
          heckePrimePowerSeq (eigenpairOfSatake S) m * (dirichletParam S.primeBase s) ^ m)
        ((1 - (S.primeBase : ℝ) ^ (2 * S.weight - 4) * (dirichletParam S.primeBase s) ^ 2) *
          localSpinorLFactor (eigenpairOfSatake S) s) := by
  set x := dirichletParam S.primeBase s
  have hnorm_geom : ∀ i : Fin 4, Summable (fun n : ℕ => ‖spinorRootVec S i ^ n * x ^ n‖) := by
    intro i
    have hb := abs_spinorRoot_mul_dirichletParam_lt_one S hTemp s hs i
    have hlt : |spinorRootVec S i * x| < 1 := lt_of_le_of_lt hb.1 hb.2
    have hgeom : Summable (fun n : ℕ => |spinorRootVec S i * x| ^ n) :=
      summable_geometric_of_abs_lt_one (by simpa using hlt)
    refine hgeom.congr ?_
    intro n
    rw [Real.norm_eq_abs, ← mul_pow, abs_pow]
  set f0 : ℕ → ℝ := fun n => spinorRootVec S 0 ^ n * x ^ n
  set f1 : ℕ → ℝ := fun n => spinorRootVec S 1 ^ n * x ^ n
  set f2 : ℕ → ℝ := fun n => spinorRootVec S 2 ^ n * x ^ n
  set f3 : ℕ → ℝ := fun n => spinorRootVec S 3 ^ n * x ^ n
  set g01 : ℕ → ℝ := fun n => ∑ kl ∈ Finset.antidiagonal n, f0 kl.1 * f1 kl.2
  set g23 : ℕ → ℝ := fun n => ∑ kl ∈ Finset.antidiagonal n, f2 kl.1 * f3 kl.2
  have hg01_norm :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm (hnorm_geom 0) (hnorm_geom 1)
  have hg23_norm :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm (hnorm_geom 2) (hnorm_geom 3)
  have hconv_eq : ∀ m : ℕ, completeSymSpinor S m * x ^ m =
      ∑ kl ∈ Finset.antidiagonal m, g01 kl.1 * g23 kl.2 := by
    intro m
    unfold completeSymSpinor
    rw [cauchySeqConv_scale_pow]
    refine Finset.sum_congr rfl ?_
    intro kl _hkl
    rw [cauchySeqConv_scale_pow, cauchySeqConv_scale_pow]
  have hcomp_norm : Summable (fun m : ℕ => ‖completeSymSpinor S m * x ^ m‖) := by
    have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hg01_norm hg23_norm
    refine h1.congr ?_
    intro m
    rw [hconv_eq m]
  have hcomp_sum : Summable (fun m : ℕ => completeSymSpinor S m * x ^ m) := hcomp_norm.of_norm
  have htsum_comp : (∑' m : ℕ, completeSymSpinor S m * x ^ m) =
      localSpinorLFactor (eigenpairOfSatake S) s := by
    have ht01 :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm_geom 0) (hnorm_geom 1)
    have ht23 :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm_geom 2) (hnorm_geom 3)
    have ht0123 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hg01_norm hg23_norm
    have hrew : (∑' m : ℕ, completeSymSpinor S m * x ^ m) =
        (∑' n : ℕ, f0 n) * (∑' n : ℕ, f1 n) * ((∑' n : ℕ, f2 n) * (∑' n : ℕ, f3 n)) := by
      calc
        (∑' m : ℕ, completeSymSpinor S m * x ^ m)
          = ∑' m : ℕ, ∑ kl ∈ Finset.antidiagonal m, g01 kl.1 * g23 kl.2 :=
              tsum_congr hconv_eq
        _ = (∑' n : ℕ, g01 n) * (∑' n : ℕ, g23 n) := ht0123.symm
        _ = (∑' n : ℕ, f0 n) * (∑' n : ℕ, f1 n) * ((∑' n : ℕ, f2 n) * (∑' n : ℕ, f3 n)) := by
              rw [← ht01, ← ht23]
    rw [hrew, ← (prod_tsum_spinorRoot_eq_localSpinorLFactor S hNorm hTemp s hs).2,
      Fin.prod_univ_four]
    have hpow_eq : ∀ i : Fin 4,
        (∑' n : ℕ, spinorRootVec S i ^ n * x ^ n) = ∑' n : ℕ, (spinorRootVec S i * x) ^ n :=
      fun i => tsum_congr fun n => by rw [mul_pow]
    rw [← hpow_eq 0, ← hpow_eq 1, ← hpow_eq 2, ← hpow_eq 3]
    ring
  have hcomp_hasSum : HasSum (fun m : ℕ => completeSymSpinor S m * x ^ m)
      (localSpinorLFactor (eigenpairOfSatake S) s) := htsum_comp ▸ hcomp_sum.hasSum
  have hdecomp := heckePrimePowerSeq_eq_completeSymSpinor S hNorm
  have htail1 : HasSum (fun m : ℕ => completeSymSpinor S (m + 2) * x ^ (m + 2))
      (localSpinorLFactor (eigenpairOfSatake S) s -
        (completeSymSpinor S 0 * x ^ 0 + completeSymSpinor S 1 * x ^ 1)) := by
    rw [hasSum_nat_add_iff (f := fun m => completeSymSpinor S m * x ^ m) 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    convert hcomp_hasSum using 1
    ring
  have htail2 := hcomp_hasSum.mul_left ((S.primeBase : ℝ) ^ (2 * S.weight - 4) * x ^ 2)
  have hshift_hasSum : HasSum (fun m : ℕ =>
        heckePrimePowerSeq (eigenpairOfSatake S) (m + 2) * x ^ (m + 2))
      (localSpinorLFactor (eigenpairOfSatake S) s -
        (completeSymSpinor S 0 * x ^ 0 + completeSymSpinor S 1 * x ^ 1) -
        (S.primeBase : ℝ) ^ (2 * S.weight - 4) * x ^ 2 *
          localSpinorLFactor (eigenpairOfSatake S) s) := by
    refine (htail1.sub htail2).congr_fun fun m => ?_
    rw [hdecomp.2.2 (m + 2) (by omega), Nat.add_sub_cancel, pow_add]
    ring
  have hraw := (hasSum_nat_add_iff
    (f := fun m => heckePrimePowerSeq (eigenpairOfSatake S) m * x ^ m) 2).mp hshift_hasSum
  have hfull_hasSum : HasSum (fun m : ℕ => heckePrimePowerSeq (eigenpairOfSatake S) m * x ^ m)
      ((1 - (S.primeBase : ℝ) ^ (2 * S.weight - 4) * x ^ 2) *
        localSpinorLFactor (eigenpairOfSatake S) s) := by
    convert hraw using 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hdecomp.1, hdecomp.2.1]
    ring
  exact ⟨hfull_hasSum.summable, hfull_hasSum⟩

/-- Summability and explicit `tsum` evaluation of the prime-power Hecke Dirichlet series on
$s > k - 3/2$ (and in particular throughout $s > k - 1/2$). -/
theorem tsum_heckePrimePower_dirichlet
    (S : SpinorSatakeRoot ℝ) (hNorm : IsSymplecticNormalized S)
    (hTemp : IsRamanujanTempered S) (s : ℝ) (hs : (S.weight : ℝ) - 3 / 2 < s) :
    Summable (fun m : ℕ =>
        heckePrimePowerSeq (eigenpairOfSatake S) m * (dirichletParam S.primeBase s) ^ m) ∧
      (∑' m : ℕ, heckePrimePowerSeq (eigenpairOfSatake S) m * (dirichletParam S.primeBase s) ^ m) =
        (1 - (S.primeBase : ℝ) ^ (2 * S.weight - 4) * (dirichletParam S.primeBase s) ^ 2) *
          localSpinorLFactor (eigenpairOfSatake S) s := by
  have h := summable_and_hasSum_heckePrimePower_dirichlet S hNorm hTemp s hs
  exact ⟨h.1, h.2.tsum_eq⟩

/-! ### Closed ground realizations over $\mathbb{Q}$ and sharpness theorems -/

/-- Closed ground realization 1 of `SiegelHeckeEigenpair ℚ`: Igusa's genus-2 cusp form
$\chi_{10} \in S_{10}(\mathrm{Sp}_4(\mathbb{Z}))$ at $p = 2$, the Saito-Kurokawa lift of
$\Delta E_6 \in S_{18}(\mathrm{SL}_2(\mathbb{Z}))$ with $a(2) = -528$, $\lambda(2) = 240$, and
$\lambda(4) = 135424$. -/
def igusaChi10Prime2 : SiegelHeckeEigenpair ℚ :=
  { lamP := 240, lamP2 := 135424, weight := 10, primeBase := 2 }

/-- Closed ground realization 2 of `SiegelHeckeEigenpair ℚ`: Igusa's genus-2 cusp form
$\chi_{10} \in S_{10}(\mathrm{Sp}_4(\mathbb{Z}))$ at $p = 3$, corresponding to $a(3) = -4284$,
$\lambda(3) = 21960$, and $\lambda(9) = 293343849$. -/
def igusaChi10Prime3 : SiegelHeckeEigenpair ℚ :=
  { lamP := 21960, lamP2 := 293343849, weight := 10, primeBase := 3 }

/-- Closed ground realization 3 of `SiegelHeckeEigenpair ℚ`: Igusa's genus-2 cusp form
$\chi_{12} \in S_{12}(\mathrm{Sp}_4(\mathbb{Z}))$ at $p = 2$, the Saito-Kurokawa lift of
$\Delta E_4 E_6 \in S_{22}(\mathrm{SL}_2(\mathbb{Z}))$ with $a(2) = -288$, $\lambda(2) = 2784$,
and $\lambda(4) = 3392512$. -/
def igusaChi12Prime2 : SiegelHeckeEigenpair ℚ :=
  { lamP := 2784, lamP2 := 3392512, weight := 12, primeBase := 2 }

/-- Closed ground realization 1 of `SpinorSatakeRoot ℚ`: Siegel Eisenstein Satake parameter at
weight $k = 6$ and prime $p = 2$, with pairwise distinct coordinates $(1, 16, 32, 6, 2)$. -/
def eisensteinSatakeK6P2 : SpinorSatakeRoot ℚ :=
  { alpha0 := 1, alpha1 := 16, alpha2 := 32, weight := 6, primeBase := 2 }

/-- Closed ground realization 2 of `SpinorSatakeRoot ℚ`: non-integer rational split Satake
parameter $(9/2, 2, 6)$ at weight $k = 4$ and prime $p = 3$, satisfying
$(9/2)^2 \cdot 2 \cdot 6 = 243 = 3^5$. -/
def splitSatakeK4P3 : SpinorSatakeRoot ℚ :=
  { alpha0 := 9 / 2, alpha1 := 2, alpha2 := 6, weight := 4, primeBase := 3 }

/-- Closed ground realization 3 of `SpinorSatakeRoot ℚ`: non-integer rational split Satake
parameter $(125/2, 4, 3125)$ at weight $k = 7$ and prime $p = 5$, satisfying
$(125/2)^2 \cdot 4 \cdot 3125 = 5^{11}$. -/
def splitSatakeK7P5 : SpinorSatakeRoot ℚ :=
  { alpha0 := 125 / 2, alpha1 := 4, alpha2 := 3125, weight := 7, primeBase := 5 }

/-- Exact Saito-Kurokawa identification, quadratic spinor coefficient $-143360$, and CAP zero at
$x = 2^{-9} = 512^{-1}$ for Igusa's $\chi_{10}$ at $p = 2$. -/
theorem igusaChi10Prime2_spinor_identities :
    igusaChi10Prime2 = saitoKurokawaEigenpair (-528 : ℚ) 10 2 ∧
      andrianovQuadCoeff igusaChi10Prime2 = -143360 ∧
      andrianovSpinorEval igusaChi10Prime2 (512 : ℚ)⁻¹ = 0 ∧
      andrianovSpinorEval igusaChi10Prime2 1 = 17148268305 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [igusaChi10Prime2, saitoKurokawaEigenpair]
  · norm_num [andrianovQuadCoeff, igusaChi10Prime2]
  · norm_num [andrianovSpinorEval, andrianovQuadCoeff, igusaChi10Prime2]
  · norm_num [andrianovSpinorEval, andrianovQuadCoeff, igusaChi10Prime2]

/-- Exact Saito-Kurokawa identification, quadratic spinor coefficient, and CAP zero at
$x = 3^{-9} = 19683^{-1}$ for Igusa's $\chi_{10}$ at $p = 3$. -/
theorem igusaChi10Prime3_spinor_identities :
    igusaChi10Prime3 = saitoKurokawaEigenpair (-4284 : ℚ) 10 3 ∧
      andrianovQuadCoeff igusaChi10Prime3 = 145851030 ∧
      andrianovSpinorEval igusaChi10Prime3 (19683 : ℚ)⁻¹ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [igusaChi10Prime3, saitoKurokawaEigenpair]
  · norm_num [andrianovQuadCoeff, igusaChi10Prime3]
  · norm_num [andrianovSpinorEval, andrianovQuadCoeff, igusaChi10Prime3]

/-- Exact Saito-Kurokawa identification, quadratic spinor coefficient, and CAP zero at
$x = 2^{-11} = 2048^{-1}$ for Igusa's $\chi_{12}$ at $p = 2$. -/
theorem igusaChi12Prime2_spinor_identities :
    igusaChi12Prime2 = saitoKurokawaEigenpair (-288 : ℚ) 12 2 ∧
      andrianovQuadCoeff igusaChi12Prime2 = 3309568 ∧
      andrianovSpinorEval igusaChi12Prime2 (2048 : ℚ)⁻¹ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [igusaChi12Prime2, saitoKurokawaEigenpair]
  · norm_num [andrianovQuadCoeff, igusaChi12Prime2]
  · norm_num [andrianovSpinorEval, andrianovQuadCoeff, igusaChi12Prime2]

/-- Symplectic normalization and exact rational evaluations for the three ground
`SpinorSatakeRoot ℚ` realizations `eisensteinSatakeK6P2`, `splitSatakeK4P3`, and
`splitSatakeK7P5`. -/
theorem ground_satake_realizations_normalized_and_eval :
    IsSymplecticNormalized eisensteinSatakeK6P2 ∧
      IsSymplecticNormalized splitSatakeK4P3 ∧
      IsSymplecticNormalized splitSatakeK7P5 ∧
      (eigenpairOfSatake splitSatakeK4P3).lamP = 189 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [IsSymplecticNormalized, similitudeProd, eisensteinSatakeK6P2]
  · norm_num [IsSymplecticNormalized, similitudeProd, splitSatakeK4P3]
  · norm_num [IsSymplecticNormalized, similitudeProd, splitSatakeK7P5]
  · norm_num [eigenpairOfSatake, splitSatakeK4P3]

/-- Exact spinor root vanishings for `eisensteinSatakeK6P2`, `splitSatakeK4P3`, and
`splitSatakeK7P5` via Andrianov's spherical theorem. -/
theorem ground_satake_spinorEval_roots :
    andrianovSpinorEval (eigenpairOfSatake eisensteinSatakeK6P2) (32 : ℚ)⁻¹ = 0 ∧
      andrianovSpinorEval (eigenpairOfSatake splitSatakeK4P3) (9 : ℚ)⁻¹ = 0 ∧
      andrianovSpinorEval (eigenpairOfSatake splitSatakeK7P5) (250 : ℚ)⁻¹ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [andrianovSpinorEval, andrianovQuadCoeff, eigenpairOfSatake, eisensteinSatakeK6P2]
  · norm_num [andrianovSpinorEval, andrianovQuadCoeff, eigenpairOfSatake, splitSatakeK4P3]
  · norm_num [andrianovSpinorEval, andrianovQuadCoeff, eigenpairOfSatake, splitSatakeK7P5]

/-- Truncated degree-4 polynomial omitting Andrianov's scalar $-p^{2k - 4} X^2$ correction term in
degree $2$. -/
noncomputable def uncorrectedSpinorPoly {K : Type*} [CommRing K]
    (E : SiegelHeckeEigenpair K) : Polynomial K :=
  1 - Polynomial.C E.lamP * Polynomial.X +
    Polynomial.C (E.lamP ^ 2 - E.lamP2) * Polynomial.X ^ 2 -
    Polynomial.C (E.lamP * (E.primeBase : K) ^ (2 * E.weight - 3)) * Polynomial.X ^ 3 +
    Polynomial.C ((E.primeBase : K) ^ (4 * E.weight - 6)) * Polynomial.X ^ 4

/-- **Sharpness Theorem 1 (Indispensability of the $-p^{2k - 4} X^2$ Correction)**: omitting
$-p^{2k - 4} X^2$ shifts `andrianovSpinorPoly` by the nonzero monomial $p^{2k - 4} X^2$ whenever
$(p : K) \ne 0$ over a domain, strictly falsifying Andrianov's factorization
`uncorrectedSpinorPoly (eigenpairOfSatake S) = satakeSpinorPoly S`. -/
theorem uncorrectedSpinorPoly_ne_satakeSpinorPoly {K : Type*} [CommRing K] [NoZeroDivisors K]
    (S : SpinorSatakeRoot K) (hS : IsSymplecticNormalized S) (hp : (S.primeBase : K) ≠ 0) :
    uncorrectedSpinorPoly (eigenpairOfSatake S) - satakeSpinorPoly S =
        Polynomial.C ((S.primeBase : K) ^ (2 * S.weight - 4)) * Polynomial.X ^ 2 ∧
      uncorrectedSpinorPoly (eigenpairOfSatake S) ≠ satakeSpinorPoly S := by
  have hdiff : uncorrectedSpinorPoly (eigenpairOfSatake S) - satakeSpinorPoly S =
      Polynomial.C ((S.primeBase : K) ^ (2 * S.weight - 4)) * Polynomial.X ^ 2 := by
    rw [← andrianov_spinor_poly_eq_satake S hS]
    unfold uncorrectedSpinorPoly andrianovSpinorPoly andrianovQuadCoeff eigenpairOfSatake
    simp only [map_sub]
    ring
  refine ⟨hdiff, fun heq => ?_⟩
  rw [heq, sub_self] at hdiff
  have hc2 := congr_arg (fun P : Polynomial K => P.coeff 2) hdiff.symm
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
    Polynomial.coeff_zero] at hc2
  exact pow_ne_zero (2 * S.weight - 4) hp hc2

/-- **Sharpness Theorem 2 (Necessity of Symplectic Central Normalization)**: over an integral
domain, whenever $\alpha_0^2 \alpha_1 \alpha_2 \ne p^{2k - 3}$ and $\lambda(p) \ne 0$, the Satake
polynomial `satakeSpinorPoly S` violates degree-3 symplectic reciprocal duality and differs from
`andrianovSpinorPoly (eigenpairOfSatake S)`. -/
theorem satakeSpinorPoly_duality_broken_of_similitude_ne
    {K : Type*} [CommRing K] [NoZeroDivisors K] (S : SpinorSatakeRoot K) (hk : 2 ≤ S.weight)
    (hsim : similitudeProd S ≠ (S.primeBase : K) ^ (2 * S.weight - 3))
    (hlam : S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2) ≠ 0) :
    (satakeSpinorPoly S).coeff 3 ≠
        (S.primeBase : K) ^ (2 * S.weight - 3) * (satakeSpinorPoly S).coeff 1 ∧
      satakeSpinorPoly S ≠ andrianovSpinorPoly (eigenpairOfSatake S) := by
  have hc := coeff_satakeSpinorPoly_outer S
  have hneq : (satakeSpinorPoly S).coeff 3 ≠
      (S.primeBase : K) ^ (2 * S.weight - 3) * (satakeSpinorPoly S).coeff 1 := by
    rw [hc.2.2.1, hc.2.1]
    intro heq
    have hsub : (similitudeProd S - (S.primeBase : K) ^ (2 * S.weight - 3)) *
        (S.alpha0 * (1 + S.alpha1) * (1 + S.alpha2)) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact hsim (sub_eq_zero.mp h0)
    · exact hlam h0
  refine ⟨hneq, fun hpoly => ?_⟩
  have hdual := (andrianovSpinorPoly_coeff_duality (eigenpairOfSatake S) hk).1
  rw [← hpoly] at hdual
  exact hneq hdual

/-- **Sharpness Theorem 3 (CAP / Saito-Kurokawa Counterexample to Ramanujan-Weissauer)**: for any
Saito-Kurokawa lift of weight $k \ge 2$ at prime $p \ge 2$, the evaluation point $s = k - 1$ lies
strictly inside the Ramanujan half-plane $s > k - 3/2$, yet $Q_{F, p}(p^{-(k - 1)}) = 0$, and the
Eisenstein Satake root violates `IsRamanujanTempered`. -/
theorem saitoKurokawa_vanishes_in_ramanujan_halfPlane
    (aP : ℝ) (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    (k : ℝ) - 3 / 2 < (k : ℝ) - 1 ∧
      andrianovSpinorEval (saitoKurokawaEigenpair aP k p)
        (dirichletParam p ((k : ℝ) - 1)) = 0 ∧
      ¬ IsRamanujanTempered (siegelEisensteinSatake (K := ℝ) k p) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  refine ⟨by linarith, ?_, fun hTemp => ?_⟩
  · rw [andrianovSpinorEval_saitoKurokawa aP k p hk]
    have hcancel : (p : ℝ) ^ (k - 1) * dirichletParam p ((k : ℝ) - 1) = 1 := by
      unfold dirichletParam
      rw [← Real.rpow_natCast, hk1, ← Real.rpow_add hp0]
      simp
    rw [hcancel, sub_self, zero_mul, zero_mul]
  · have hb2 := hTemp.2.2 2
    have hv2 : spinorRootVec (siegelEisensteinSatake (K := ℝ) k p) 2 = (p : ℝ) ^ (k - 1) := by
      simp [spinorRootVec, siegelEisensteinSatake]
    rw [hv2, abs_of_pos (pow_pos hp0 _), ← Real.rpow_natCast, hk1] at hb2
    dsimp only [siegelEisensteinSatake] at hb2
    exact not_le_of_gt (Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)) hb2

/-- **Sharpness Theorem 4 (Boundary Divergence at $|\beta_i \cdot p^{-s}| \ge 1$)**: whenever a
spinor root satisfies $1 \le |\beta_i \cdot p^{-s}|$ (such as at the CAP boundary $s = k - 1$ of
`siegelEisensteinSatake`), the geometric spinor Euler series fails to be summable. -/
theorem not_summable_spinorRoot_geometric_of_one_le
    (S : SpinorSatakeRoot ℝ) (i : Fin 4) (s : ℝ) (_hp : 2 ≤ S.primeBase)
    (hge : 1 ≤ |spinorRootVec S i * dirichletParam S.primeBase s|) :
    ¬ Summable (fun n : ℕ => (spinorRootVec S i * dirichletParam S.primeBase s) ^ n) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  rcases htend (1 / 2) (by norm_num) with ⟨N, hN⟩
  specialize hN N (le_refl N)
  rw [Real.dist_eq, sub_zero, abs_pow] at hN
  have hpow : (1 : ℝ) ≤ |spinorRootVec S i * dirichletParam S.primeBase s| ^ N :=
    one_le_pow₀ hge
  linarith

end NumberTheory.Automorphic.AndrianovSpinPol
