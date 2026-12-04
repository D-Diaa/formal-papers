module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Polarized Unramified Satake Parameters and Discrete Spectral Multiplicity Isolation

This module develops the algebraic theory of unramified Satake parameters, base-change power
lifting, weight-polarized conjugate-self-dual unitary symmetry, and away-from-`p` Hecke idempotent
multiplicity isolation in `namespace NumberTheory.KottwitzShinTrace`, following R. E. Kottwitz
(1992), *J. Amer. Math. Soc.* 5, 373–444 and S. W. Shin (2011), *Ann. of Math.* (2) 173,
1645–1741:

1. **Unramified Satake parameters and Frobenius matrices**: `UnramifiedSatakeParam E n` packages
   ordered `n`-tuples of nonzero Frobenius eigenvalues over a coefficient field `E`, together with
   the degree-`r` power trace `satakePowerTrace`, contragredient `contragredient`, scalar twist
   `twistBy`, degree-`m` unramified base-change power lift `baseChangePow`, and diagonal Frobenius
   matrix `frobDiagMatrix`, establishing degree-zero rank evaluation, base-change power laws,
   twist homogeneity, and matrix trace and determinant identities.
2. **Polarized conjugate-self-dual unitary symmetry**: `IsPolarizedConjugateSelfDual S S_conj q`
   asserts a Weyl permutation `σ : Equiv.Perm (Fin n)` with
   `S_conj.alpha i = q * (S.alpha (σ i))⁻¹`, yielding involutive symmetry
   (`IsPolarizedConjugateSelfDual.symm`), base-change stability
   (`IsPolarizedConjugateSelfDual.baseChangePow`), power-trace duality
   (`satakePowerTrace_eq_of_isPolarizedConjugateSelfDual`), and permutation invariance of diagonal
   Frobenius characteristic polynomials (`charpoly_frobDiagMatrix_eq_of_isPolarized`) and
   determinants (`det_frobDiagMatrix_mul_eq_of_isPolarized`).
3. **Satake-weighted discrete spectral sums and Hecke idempotent isolation**:
   `DiscreteSpectralConstituent E n` and `satakeSpectralSum` formalize finite sums of automorphic
   multiplicities weighted by away-from-`p` Hecke traces and Satake power traces, proving
   base-change degree compatibility (`satakeSpectralSum_mul_deg`), polarized spectral duality
   (`satakeSpectralSum_eq_of_isPolarized`), single-constituent isolation under idempotent Hecke
   separation (`satakeSpectralSum_eq_single_of_idempotent`), degree-zero dimension evaluation
   (`satakeSpectralSum_zero_of_idempotent`), characteristic-zero nonvanishing, and division
   recovery of `satakePowerTrace`.
4. **Concrete rational producers and sharpness counterexamples**: explicit rank-2 (`(1, p)`) and
   asymmetric rank-3 (`(1, 2, 6)` vs `(1, 3, 6)` at weight `6`) polarized Satake pairs and
   two-constituent discrete spectra, alongside sharpness counterexamples for unpolarized pairs
   (`(1, 2)` vs `(1, 5)`) and unseparated away-from-`p` Hecke traces
   (`exists_unseparated_hecke_spectralSum_ne_single`).

## Main declarations

* `NumberTheory.KottwitzShinTrace.UnramifiedSatakeParam`, `satakePowerTrace`, `contragredient`,
  `twistBy`, `baseChangePow`, `frobDiagMatrix`
* `NumberTheory.KottwitzShinTrace.satakePowerTrace_zero`, `satakePowerTrace_baseChangePow`,
  `satakePowerTrace_twistBy`, `trace_frobDiagMatrix_pow`
* `NumberTheory.KottwitzShinTrace.IsPolarizedConjugateSelfDual`,
  `IsPolarizedConjugateSelfDual.symm`, `IsPolarizedConjugateSelfDual.baseChangePow`,
  `satakePowerTrace_eq_of_isPolarizedConjugateSelfDual`,
  `charpoly_frobDiagMatrix_eq_of_isPolarized`
* `NumberTheory.KottwitzShinTrace.DiscreteSpectralConstituent`, `satakeSpectralSum`,
  `satakeSpectralSum_mul_deg`, `satakeSpectralSum_eq_single_of_idempotent`,
  `satakeSpectralSum_zero_of_idempotent`
* `NumberTheory.KottwitzShinTrace.selfDualRankTwoSatake`, `asymmetricRankThreeUnitaryPair`,
  `exists_unseparated_hecke_spectralSum_ne_single`
-/

@[expose] public section

namespace NumberTheory.KottwitzShinTrace

section UnramifiedSatake

/-- An unramified Satake parameter of rank `n` with coefficients in a field `E`, consisting of an
ordered tuple of `n` nonzero Frobenius eigenvalues `alpha : Fin n → E`. -/
structure UnramifiedSatakeParam (E : Type*) [Field E] (n : ℕ) where
  /-- The ordered tuple of `n` unramified Frobenius eigenvalues in `E`. -/
  alpha : Fin n → E
  /-- Every unramified Satake eigenvalue is nonzero in the coefficient field `E`. -/
  alpha_ne_zero : ∀ i : Fin n, alpha i ≠ 0

/-- Extensionality for `UnramifiedSatakeParam`: two rank-`n` Satake parameters coincide when their
eigenvalue tuples agree at every coordinate. -/
theorem UnramifiedSatakeParam.ext {E : Type*} [Field E] {n : ℕ}
    {S₁ S₂ : UnramifiedSatakeParam E n} (h : ∀ i : Fin n, S₁.alpha i = S₂.alpha i) :
    S₁ = S₂ := by
  rcases S₁ with ⟨a₁, _⟩
  rcases S₂ with ⟨a₂, _⟩
  congr
  exact funext h

/-- The degree-`r` Satake power trace `∑ i : Fin n, (S.alpha i) ^ r` attached to an unramified
Satake parameter `S`. -/
def UnramifiedSatakeParam.satakePowerTrace {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (r : ℕ) : E :=
  ∑ i : Fin n, (S.alpha i) ^ r

/-- The contragredient unramified Satake parameter `S^\vee`, obtained by inverting each Satake
eigenvalue `S.alpha i`. -/
def UnramifiedSatakeParam.contragredient {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) : UnramifiedSatakeParam E n where
  alpha i := (S.alpha i)⁻¹
  alpha_ne_zero i := inv_ne_zero (S.alpha_ne_zero i)

/-- Nonzero scalar twist `c · S` of an unramified Satake parameter `S` by `c ≠ 0` in `E`. -/
def UnramifiedSatakeParam.twistBy {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (c : E) (hc : c ≠ 0) : UnramifiedSatakeParam E n where
  alpha i := c * S.alpha i
  alpha_ne_zero i := mul_ne_zero hc (S.alpha_ne_zero i)

/-- Unramified degree-`m` base-change power lift `BC_m(S)`, raising every Satake eigenvalue to its
`m`-th power. -/
def UnramifiedSatakeParam.baseChangePow {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (m : ℕ) : UnramifiedSatakeParam E n where
  alpha i := (S.alpha i) ^ m
  alpha_ne_zero i := pow_ne_zero m (S.alpha_ne_zero i)

/-- The `n × n` diagonal Frobenius matrix `Matrix.diagonal S.alpha` realizing an unramified Satake
parameter `S`. -/
def UnramifiedSatakeParam.frobDiagMatrix {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) : Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal S.alpha

/-- Evaluating the Satake power trace at degree `r = 0` yields the rank `(n : E)`. -/
@[scoped simp]
theorem satakePowerTrace_zero {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) :
    S.satakePowerTrace 0 = (n : E) := by
  unfold UnramifiedSatakeParam.satakePowerTrace
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Evaluating the Satake power trace at degree `r = 1` sums the Satake eigenvalues directly. -/
theorem satakePowerTrace_one {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) :
    S.satakePowerTrace 1 = ∑ i : Fin n, S.alpha i := by
  unfold UnramifiedSatakeParam.satakePowerTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  exact pow_one (S.alpha i)

/-- Taking the contragredient twice restores the original unramified Satake parameter. -/
@[scoped simp]
theorem contragredient_contragredient {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) :
    S.contragredient.contragredient = S := by
  apply UnramifiedSatakeParam.ext
  intro i
  exact inv_inv (S.alpha i)

/-- Iterated base-change power lifts compose multiplicatively in the extension degrees. -/
@[scoped simp]
theorem baseChangePow_mul {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (m₁ m₂ : ℕ) :
    (S.baseChangePow m₁).baseChangePow m₂ = S.baseChangePow (m₁ * m₂) := by
  apply UnramifiedSatakeParam.ext
  intro i
  change ((S.alpha i) ^ m₁) ^ m₂ = (S.alpha i) ^ (m₁ * m₂)
  exact (pow_mul (S.alpha i) m₁ m₂).symm

/-- Contragredient inversion commutes with degree-`m` unramified base-change power lifting. -/
theorem contragredient_baseChangePow {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (m : ℕ) :
    (S.baseChangePow m).contragredient = S.contragredient.baseChangePow m := by
  apply UnramifiedSatakeParam.ext
  intro i
  change ((S.alpha i) ^ m)⁻¹ = ((S.alpha i)⁻¹) ^ m
  exact (inv_pow (S.alpha i) m).symm

/-- Base-change power compatibility for Satake power traces: the degree-`r` power trace of
`S.baseChangePow m` equals the degree-`(m * r)` power trace of `S`. -/
@[scoped simp]
theorem satakePowerTrace_baseChangePow {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (m r : ℕ) :
    (S.baseChangePow m).satakePowerTrace r = S.satakePowerTrace (m * r) := by
  unfold UnramifiedSatakeParam.satakePowerTrace UnramifiedSatakeParam.baseChangePow
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (pow_mul (S.alpha i) m r).symm

/-- Scalar-twist homogeneity for Satake power traces: twisting `S` by `c ≠ 0` scales the degree-`r`
power trace by `c ^ r`. -/
@[scoped simp]
theorem satakePowerTrace_twistBy {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (c : E) (hc : c ≠ 0) (r : ℕ) :
    (S.twistBy c hc).satakePowerTrace r = c ^ r * S.satakePowerTrace r := by
  unfold UnramifiedSatakeParam.satakePowerTrace UnramifiedSatakeParam.twistBy
  calc
    ∑ i : Fin n, (c * S.alpha i) ^ r
        = ∑ i : Fin n, c ^ r * (S.alpha i) ^ r := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact mul_pow c (S.alpha i) r
    _ = c ^ r * ∑ i : Fin n, (S.alpha i) ^ r := by
          rw [← Finset.mul_sum]

/-- The diagonal Frobenius matrix of `S.baseChangePow m` equals the `m`-th matrix power of
`S.frobDiagMatrix`. -/
theorem frobDiagMatrix_baseChangePow {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (m : ℕ) :
    (S.baseChangePow m).frobDiagMatrix = S.frobDiagMatrix ^ m := by
  unfold UnramifiedSatakeParam.frobDiagMatrix UnramifiedSatakeParam.baseChangePow
  rw [Matrix.diagonal_pow]
  rfl

/-- Matrix-trace realization of Satake power traces: the trace of the `r`-th power of the diagonal
Frobenius matrix `S.frobDiagMatrix` equals `S.satakePowerTrace r`. -/
theorem trace_frobDiagMatrix_pow {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) (r : ℕ) :
    ((S.frobDiagMatrix) ^ r).trace = S.satakePowerTrace r := by
  unfold UnramifiedSatakeParam.frobDiagMatrix UnramifiedSatakeParam.satakePowerTrace
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

/-- The determinant of `S.frobDiagMatrix` equals the product of the Satake eigenvalues and is
invertible (nonzero) in `E`. -/
theorem det_frobDiagMatrix_eq_prod_and_ne_zero {E : Type*} [Field E] {n : ℕ}
    (S : UnramifiedSatakeParam E n) :
    S.frobDiagMatrix.det = (∏ i : Fin n, S.alpha i) ∧ S.frobDiagMatrix.det ≠ 0 := by
  have hdet : S.frobDiagMatrix.det = ∏ i : Fin n, S.alpha i := Matrix.det_diagonal
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => S.alpha_ne_zero i

end UnramifiedSatake

section PolarizedSymmetry

/-- Polarized conjugate-self-dual unitary symmetry of weight scalar `qWeight` between two rank-`n`
unramified Satake parameters `S` and `S_conj`: up to a Weyl permutation `σ : Equiv.Perm (Fin n)`,
each eigenvalue of `S_conj` equals `qWeight * (S.alpha (σ i))⁻¹`. -/
def IsPolarizedConjugateSelfDual {E : Type*} [Field E] {n : ℕ}
    (S S_conj : UnramifiedSatakeParam E n) (qWeight : E) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, S_conj.alpha i = qWeight * (S.alpha (σ i))⁻¹

/-- In positive rank `0 < n`, any polarization weight scalar `qWeight` witnessing
`IsPolarizedConjugateSelfDual S S_conj qWeight` is automatically nonzero because Satake eigenvalues
are nonzero. -/
theorem qWeight_ne_zero_of_isPolarizedConjugateSelfDual {E : Type*} [Field E] {n : ℕ}
    {S S_conj : UnramifiedSatakeParam E n} {qWeight : E}
    (hn : 0 < n) (h : IsPolarizedConjugateSelfDual S S_conj qWeight) :
    qWeight ≠ 0 := by
  rcases h with ⟨σ, hσ⟩
  intro hq_zero
  let i₀ : Fin n := ⟨0, hn⟩
  have h_eq : S_conj.alpha i₀ = 0 := by
    rw [hσ i₀, hq_zero, zero_mul]
  exact S_conj.alpha_ne_zero i₀ h_eq

/-- Involutive symmetry of polarized conjugate-self-duality: when `qWeight ≠ 0`, if `(S, S_conj)`
is polarized of weight `qWeight` via `σ`, then `(S_conj, S)` is polarized of weight `qWeight` via
`σ.symm`. -/
theorem IsPolarizedConjugateSelfDual.symm {E : Type*} [Field E] {n : ℕ}
    {S S_conj : UnramifiedSatakeParam E n} {qWeight : E}
    (h : IsPolarizedConjugateSelfDual S S_conj qWeight) (hq : qWeight ≠ 0) :
    IsPolarizedConjugateSelfDual S_conj S qWeight := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ.symm, fun i => ?_⟩
  have h_eval : S_conj.alpha (σ.symm i) = qWeight * (S.alpha i)⁻¹ := by
    simpa [σ.apply_symm_apply] using hσ (σ.symm i)
  calc
    S.alpha i = ((S.alpha i)⁻¹)⁻¹ := (inv_inv (S.alpha i)).symm
    _ = (qWeight⁻¹ * (qWeight * (S.alpha i)⁻¹))⁻¹ := by
          rw [inv_mul_cancel_left₀ hq]
    _ = (qWeight⁻¹ * S_conj.alpha (σ.symm i))⁻¹ := by
          rw [h_eval]
    _ = qWeight * (S_conj.alpha (σ.symm i))⁻¹ := by
          rw [mul_inv, inv_inv]

/-- Base-change stability of polarized conjugate-self-duality: degree-`m` base change preserves
polarization while raising the weight scalar `qWeight` to `qWeight ^ m`. -/
theorem IsPolarizedConjugateSelfDual.baseChangePow {E : Type*} [Field E] {n : ℕ}
    {S S_conj : UnramifiedSatakeParam E n} {qWeight : E}
    (h : IsPolarizedConjugateSelfDual S S_conj qWeight) (m : ℕ) :
    IsPolarizedConjugateSelfDual (S.baseChangePow m) (S_conj.baseChangePow m) (qWeight ^ m) := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ, fun i => ?_⟩
  change (S_conj.alpha i) ^ m = qWeight ^ m * ((S.alpha (σ i)) ^ m)⁻¹
  rw [hσ i, mul_pow, inv_pow]

/-- Polarized power-sum trace duality: under `IsPolarizedConjugateSelfDual S S_conj qWeight`, the
degree-`r` Satake power trace of `S_conj` equals `qWeight ^ r` times the degree-`r` power trace of
`S.contragredient`. -/
theorem satakePowerTrace_eq_of_isPolarizedConjugateSelfDual {E : Type*} [Field E] {n : ℕ}
    {S S_conj : UnramifiedSatakeParam E n} {qWeight : E}
    (h : IsPolarizedConjugateSelfDual S S_conj qWeight) (r : ℕ) :
    S_conj.satakePowerTrace r = qWeight ^ r * S.contragredient.satakePowerTrace r := by
  rcases h with ⟨σ, hσ⟩
  unfold UnramifiedSatakeParam.satakePowerTrace UnramifiedSatakeParam.contragredient
  calc
    ∑ i : Fin n, (S_conj.alpha i) ^ r
        = ∑ i : Fin n, (qWeight * (S.alpha (σ i))⁻¹) ^ r := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hσ i]
    _ = ∑ i : Fin n, qWeight ^ r * ((S.alpha (σ i))⁻¹) ^ r := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact mul_pow qWeight (S.alpha (σ i))⁻¹ r
    _ = qWeight ^ r * ∑ i : Fin n, ((S.alpha (σ i))⁻¹) ^ r := by
          rw [← Finset.mul_sum]
    _ = qWeight ^ r * ∑ i : Fin n, ((S.alpha i)⁻¹) ^ r := by
          rw [Equiv.sum_comp σ (fun j : Fin n => ((S.alpha j)⁻¹) ^ r)]

/-- Polarized characteristic polynomial invariance: when `qWeight ≠ 0` and `(S, S_conj)` is
polarized of weight `qWeight`, the diagonal Frobenius matrix of `S_conj` has the exact same
characteristic polynomial as the `qWeight`-twisted contragredient diagonal Frobenius matrix of `S`.
-/
theorem charpoly_frobDiagMatrix_eq_of_isPolarized {E : Type*} [Field E] {n : ℕ}
    {S S_conj : UnramifiedSatakeParam E n} {qWeight : E}
    (hq : qWeight ≠ 0) (h : IsPolarizedConjugateSelfDual S S_conj qWeight) :
    S_conj.frobDiagMatrix.charpoly =
      ((S.contragredient.twistBy qWeight hq).frobDiagMatrix).charpoly := by
  rcases h with ⟨σ, hσ⟩
  unfold UnramifiedSatakeParam.frobDiagMatrix
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  calc
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (S_conj.alpha i))
        = ∏ i : Fin n, (Polynomial.X - Polynomial.C (qWeight * (S.alpha (σ i))⁻¹)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hσ i]
    _ = ∏ i : Fin n,
          (Polynomial.X - Polynomial.C ((S.contragredient.twistBy qWeight hq).alpha i)) := by
          exact Equiv.prod_comp σ
            (fun j : Fin n => Polynomial.X - Polynomial.C (qWeight * (S.alpha j)⁻¹))

/-- Polarized determinant pairing: under `IsPolarizedConjugateSelfDual S S_conj qWeight`, the
product of the determinants of `S_conj.frobDiagMatrix` and `S.frobDiagMatrix` equals `qWeight ^ n`.
-/
theorem det_frobDiagMatrix_mul_eq_of_isPolarized {E : Type*} [Field E] {n : ℕ}
    {S S_conj : UnramifiedSatakeParam E n} {qWeight : E}
    (h : IsPolarizedConjugateSelfDual S S_conj qWeight) :
    S_conj.frobDiagMatrix.det * S.frobDiagMatrix.det = qWeight ^ n := by
  rcases h with ⟨σ, hσ⟩
  unfold UnramifiedSatakeParam.frobDiagMatrix
  rw [Matrix.det_diagonal, Matrix.det_diagonal]
  have h_conj_prod :
      (∏ i : Fin n, S_conj.alpha i) = qWeight ^ n * ∏ i : Fin n, (S.alpha i)⁻¹ := by
    calc
      (∏ i : Fin n, S_conj.alpha i)
          = ∏ i : Fin n, (qWeight * (S.alpha (σ i))⁻¹) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hσ i]
      _ = (∏ _i : Fin n, qWeight) * ∏ i : Fin n, (S.alpha (σ i))⁻¹ := by
            exact Finset.prod_mul_distrib
      _ = qWeight ^ n * ∏ i : Fin n, (S.alpha (σ i))⁻¹ := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = qWeight ^ n * ∏ i : Fin n, (S.alpha i)⁻¹ := by
            rw [Equiv.prod_comp σ (fun j : Fin n => (S.alpha j)⁻¹)]
  rw [h_conj_prod, mul_assoc, ← Finset.prod_mul_distrib]
  have h_cancel : (∏ i : Fin n, (S.alpha i)⁻¹ * S.alpha i) = 1 := by
    calc
      (∏ i : Fin n, (S.alpha i)⁻¹ * S.alpha i)
          = ∏ _i : Fin n, (1 : E) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            exact inv_mul_cancel₀ (S.alpha_ne_zero i)
      _ = 1 := Finset.prod_const_one
  rw [h_cancel, mul_one]

end PolarizedSymmetry

section SpectralMultiplicity

/-- A discrete automorphic spectral constituent of rank `n` over a coefficient field `E`, bundling
its discrete multiplicity `multiplicity : ℕ`, its away-from-`p` Hecke trace `heckeAwayTrace : E`,
and its unramified Satake parameter `satakeParam : UnramifiedSatakeParam E n`. -/
structure DiscreteSpectralConstituent (E : Type*) [Field E] (n : ℕ) where
  /-- Discrete automorphic multiplicity of the constituent. -/
  multiplicity : ℕ
  /-- Trace of the fixed away-from-`p` Hecke test operator on the constituent. -/
  heckeAwayTrace : E
  /-- Unramified local Satake parameter at the split prime `p`. -/
  satakeParam : UnramifiedSatakeParam E n

/-- Unramified degree-`m` base-change lift of a discrete spectral constituent, preserving its
multiplicity and away-from-`p` Hecke trace while applying `baseChangePow m` to `satakeParam`. -/
def DiscreteSpectralConstituent.baseChangePow {E : Type*} [Field E] {n : ℕ}
    (C : DiscreteSpectralConstituent E n) (m : ℕ) : DiscreteSpectralConstituent E n :=
  { C with satakeParam := C.satakeParam.baseChangePow m }

/-- Contragredient of a discrete spectral constituent on the local Satake factor, preserving its
multiplicity and away-from-`p` Hecke trace. -/
def DiscreteSpectralConstituent.contragredient {E : Type*} [Field E] {n : ℕ}
    (C : DiscreteSpectralConstituent E n) : DiscreteSpectralConstituent E n :=
  { C with satakeParam := C.satakeParam.contragredient }

/-- The degree-`r` Satake-weighted discrete spectral sum over a finite `k`-constituent family
`spec`, weighting each `satakePowerTrace r` by `multiplicity * heckeAwayTrace`. -/
def satakeSpectralSum {E : Type*} [Field E] {n k : ℕ}
    (spec : Fin k → DiscreteSpectralConstituent E n) (r : ℕ) : E :=
  ∑ j : Fin k,
    (spec j).multiplicity * (spec j).heckeAwayTrace * (spec j).satakeParam.satakePowerTrace r

/-- Base-change degree compatibility for `satakeSpectralSum`: replacing each constituent's Satake
parameter by `.baseChangePow m` evaluates the original spectral sum at degree `m * r`. -/
@[scoped simp]
theorem satakeSpectralSum_mul_deg {E : Type*} [Field E] {n k : ℕ}
    (spec : Fin k → DiscreteSpectralConstituent E n) (m r : ℕ) :
    satakeSpectralSum (fun j => (spec j).baseChangePow m) r =
      satakeSpectralSum spec (m * r) := by
  unfold satakeSpectralSum DiscreteSpectralConstituent.baseChangePow
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [satakePowerTrace_baseChangePow]

/-- Polarized spectral duality for `satakeSpectralSum`: if two spectra `spec` and `spec_conj` have
matching multiplicities and away-from-`p` Hecke traces and pointwise weight-`qWeight` polarized
Satake parameters, then `satakeSpectralSum spec_conj r` equals `qWeight ^ r` times the
contragredient spectral sum. -/
theorem satakeSpectralSum_eq_of_isPolarized {E : Type*} [Field E] {n k : ℕ}
    (spec spec_conj : Fin k → DiscreteSpectralConstituent E n) (qWeight : E)
    (h_mult : ∀ j : Fin k, (spec_conj j).multiplicity = (spec j).multiplicity)
    (h_hecke : ∀ j : Fin k, (spec_conj j).heckeAwayTrace = (spec j).heckeAwayTrace)
    (h_pol : ∀ j : Fin k,
      IsPolarizedConjugateSelfDual (spec j).satakeParam (spec_conj j).satakeParam qWeight)
    (r : ℕ) :
    satakeSpectralSum spec_conj r =
      qWeight ^ r * satakeSpectralSum (fun j => (spec j).contragredient) r := by
  unfold satakeSpectralSum DiscreteSpectralConstituent.contragredient
  calc
    ∑ j : Fin k,
        ((spec_conj j).multiplicity : E) * (spec_conj j).heckeAwayTrace *
          (spec_conj j).satakeParam.satakePowerTrace r
        = ∑ j : Fin k,
            qWeight ^ r *
              (((spec j).multiplicity : E) * (spec j).heckeAwayTrace *
                (spec j).satakeParam.contragredient.satakePowerTrace r) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_mult j, h_hecke j,
            satakePowerTrace_eq_of_isPolarizedConjugateSelfDual (h_pol j) r]
          ring
    _ = qWeight ^ r *
          ∑ j : Fin k,
            ((spec j).multiplicity : E) * (spec j).heckeAwayTrace *
              (spec j).satakeParam.contragredient.satakePowerTrace r := by
          rw [← Finset.mul_sum]

/-- Idempotent Hecke isolation: when an away-from-`p` Hecke projector has trace `1` on constituent
`j₀` and trace `0` on all `j ≠ j₀`, the spectral sum collapses to the isolated multiplicity-weighted
Satake power trace of `j₀` at every degree `r`. -/
theorem satakeSpectralSum_eq_single_of_idempotent {E : Type*} [Field E] {n k : ℕ}
    (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (h_other : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0) (r : ℕ) :
    satakeSpectralSum spec r =
      ((spec j₀).multiplicity : E) * (spec j₀).satakeParam.satakePowerTrace r := by
  unfold satakeSpectralSum
  rw [Finset.sum_eq_single j₀]
  · rw [hj₀, mul_one]
  · intro j _ hj_ne
    rw [h_other j hj_ne, mul_zero, zero_mul]
  · intro hj₀_not_mem
    exact False.elim (hj₀_not_mem (Finset.mem_univ j₀))

/-- Degree-zero dimension formula under idempotent Hecke isolation: evaluating the isolated spectral
sum at `r = 0` yields `((spec j₀).multiplicity * n : E)`. -/
theorem satakeSpectralSum_zero_of_idempotent {E : Type*} [Field E] {n k : ℕ}
    (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (h_other : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0) :
    satakeSpectralSum spec 0 = ((spec j₀).multiplicity * n : E) := by
  rw [satakeSpectralSum_eq_single_of_idempotent spec j₀ hj₀ h_other 0, satakePowerTrace_zero]

/-- Over a characteristic-zero coefficient field `E`, the degree-zero idempotent-isolated spectral
sum is strictly nonzero whenever `0 < (spec j₀).multiplicity` and `0 < n`. -/
theorem satakeSpectralSum_zero_ne_zero_of_idempotent {E : Type*} [Field E] [CharZero E]
    {n k : ℕ} (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (h_other : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0)
    (hm : 0 < (spec j₀).multiplicity) (hn : 0 < n) :
    satakeSpectralSum spec 0 ≠ 0 := by
  rw [satakeSpectralSum_zero_of_idempotent spec j₀ hj₀ h_other]
  have hm_ne : ((spec j₀).multiplicity : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn_ne : (n : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  exact mul_ne_zero hm_ne hn_ne

/-- Over a characteristic-zero field `E`, positive multiplicity `0 < (spec j₀).multiplicity` under
idempotent Hecke isolation recovers the exact unramified Satake power trace of `j₀` by dividing
`satakeSpectralSum spec r` by `((spec j₀).multiplicity : E)`. -/
theorem satakePowerTrace_eq_div_of_idempotent {E : Type*} [Field E] [CharZero E]
    {n k : ℕ} (spec : Fin k → DiscreteSpectralConstituent E n) (j₀ : Fin k)
    (hj₀ : (spec j₀).heckeAwayTrace = 1)
    (h_other : ∀ j : Fin k, j ≠ j₀ → (spec j).heckeAwayTrace = 0)
    (hm : 0 < (spec j₀).multiplicity) (r : ℕ) :
    (spec j₀).satakeParam.satakePowerTrace r =
      satakeSpectralSum spec r / ((spec j₀).multiplicity : E) := by
  have hm_ne : ((spec j₀).multiplicity : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [satakeSpectralSum_eq_single_of_idempotent spec j₀ hj₀ h_other r]
  exact (mul_div_cancel_left₀ ((spec j₀).satakeParam.satakePowerTrace r) hm_ne).symm

end SpectralMultiplicity

section ConcreteProducersAndSharpness

/-- Concrete Producer 1: the rank-2 rational unramified Satake parameter `![1, p]` for any nonzero
rational scalar `p ≠ 0`, modeling a weight-`1` polarized self-dual rank-2 Frobenius pair. -/
def selfDualRankTwoSatake (p : ℚ) (hp : p ≠ 0) : UnramifiedSatakeParam ℚ 2 where
  alpha := ![1, p]
  alpha_ne_zero i := by
    fin_cases i
    · norm_num
    · simpa using hp

/-- The rank-2 Satake parameter `selfDualRankTwoSatake p hp = ![1, p]` is polarized
conjugate-self-dual to itself of weight `p` via the transposition `Equiv.swap 0 1`. -/
theorem isPolarizedConjugateSelfDual_selfDualRankTwoSatake (p : ℚ) (hp : p ≠ 0) :
    IsPolarizedConjugateSelfDual
      (selfDualRankTwoSatake p hp) (selfDualRankTwoSatake p hp) p := by
  refine ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), fun i => ?_⟩
  fin_cases i
  · change (1 : ℚ) = p * p⁻¹
    exact (mul_inv_cancel₀ hp).symm
  · change p = p * (1 : ℚ)⁻¹
    norm_num

/-- Explicit power-trace formula `1 + p ^ r` for `selfDualRankTwoSatake p hp`. -/
theorem satakePowerTrace_selfDualRankTwoSatake (p : ℚ) (hp : p ≠ 0) (r : ℕ) :
    (selfDualRankTwoSatake p hp).satakePowerTrace r = 1 + p ^ r := by
  unfold UnramifiedSatakeParam.satakePowerTrace selfDualRankTwoSatake
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow]

/-- Left member `![1, 2, 6]` of the concrete asymmetric rank-3 polarized unitary Satake pair over
`ℚ` at weight `qWeight = 6`. -/
def asymmetricRankThreeLeft : UnramifiedSatakeParam ℚ 3 where
  alpha := ![1, 2, 6]
  alpha_ne_zero i := by
    fin_cases i
    · norm_num
    · norm_num
    · norm_num

/-- Right member `![1, 3, 6]` of the concrete asymmetric rank-3 polarized unitary Satake pair over
`ℚ` at weight `qWeight = 6`. -/
def asymmetricRankThreeRight : UnramifiedSatakeParam ℚ 3 where
  alpha := ![1, 3, 6]
  alpha_ne_zero i := by
    fin_cases i
    · norm_num
    · norm_num
    · norm_num

/-- Concrete Producer 2: the asymmetric rank-3 rational Satake pair `(! [1, 2, 6], ![1, 3, 6])`
exhibiting genuine conjugate asymmetry (`S.alpha ≠ S_conj.alpha`) while satisfying weight-`6`
polarized conjugate-self-duality via coordinate reversal `(0 2)`. -/
def asymmetricRankThreeUnitaryPair : UnramifiedSatakeParam ℚ 3 × UnramifiedSatakeParam ℚ 3 :=
  (asymmetricRankThreeLeft, asymmetricRankThreeRight)

/-- The two components of `asymmetricRankThreeUnitaryPair` have genuinely distinct ordered Satake
tuples (`![1, 2, 6] ≠ ![1, 3, 6]`). -/
theorem asymmetricRankThreeUnitaryPair_alpha_ne :
    asymmetricRankThreeUnitaryPair.1.alpha ≠ asymmetricRankThreeUnitaryPair.2.alpha := by
  intro h_eq
  have h_mid :
      asymmetricRankThreeUnitaryPair.1.alpha 1 = asymmetricRankThreeUnitaryPair.2.alpha 1 :=
    congrFun h_eq 1
  change (2 : ℚ) = 3 at h_mid
  norm_num at h_mid

/-- Despite `![1, 2, 6] ≠ ![1, 3, 6]`, `asymmetricRankThreeUnitaryPair` satisfies
`IsPolarizedConjugateSelfDual` at weight `qWeight = 6` via the reversal `Equiv.swap 0 2`
(`6 / 6 = 1`, `6 / 2 = 3`, `6 / 1 = 6`). -/
theorem isPolarizedConjugateSelfDual_asymmetricRankThreeUnitaryPair :
    IsPolarizedConjugateSelfDual
      asymmetricRankThreeUnitaryPair.1 asymmetricRankThreeUnitaryPair.2 6 := by
  refine ⟨Equiv.swap (0 : Fin 3) (2 : Fin 3), fun i => ?_⟩
  fin_cases i
  · change (1 : ℚ) = 6 * (6 : ℚ)⁻¹
    norm_num
  · change (3 : ℚ) = 6 * (2 : ℚ)⁻¹
    norm_num
  · change (6 : ℚ) = 6 * (1 : ℚ)⁻¹
    norm_num

/-- Both the right-hand Frobenius matrix of `asymmetricRankThreeUnitaryPair` and the `6`-twisted
contragredient of the left-hand Frobenius matrix share the cubic characteristic polynomial
`(X - 1)(X - 3)(X - 6)`. -/
theorem charpoly_asymmetricRankThreeUnitaryPair :
    asymmetricRankThreeUnitaryPair.2.frobDiagMatrix.charpoly =
      ((asymmetricRankThreeUnitaryPair.1.contragredient.twistBy 6
        (by norm_num)).frobDiagMatrix).charpoly ∧
    asymmetricRankThreeUnitaryPair.2.frobDiagMatrix.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) *
        (Polynomial.X - Polynomial.C 6) := by
  have h_eq :
      asymmetricRankThreeUnitaryPair.2.frobDiagMatrix.charpoly =
        ((asymmetricRankThreeUnitaryPair.1.contragredient.twistBy 6
          (by norm_num)).frobDiagMatrix).charpoly :=
    charpoly_frobDiagMatrix_eq_of_isPolarized (by norm_num)
      isPolarizedConjugateSelfDual_asymmetricRankThreeUnitaryPair
  refine ⟨h_eq, ?_⟩
  unfold asymmetricRankThreeUnitaryPair asymmetricRankThreeRight
    UnramifiedSatakeParam.frobDiagMatrix
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
  rfl

/-- Concrete two-constituent rank-3 discrete automorphic spectrum built from
`asymmetricRankThreeUnitaryPair`, where an away-from-`p` Hecke idempotent isolates the first
constituent (`multiplicity = 2`) and annihilates the second (`multiplicity = 5`). -/
def asymmetricRankThreeSpectrum : Fin 2 → DiscreteSpectralConstituent ℚ 3 :=
  ![{ multiplicity := 2, heckeAwayTrace := 1, satakeParam := asymmetricRankThreeUnitaryPair.1 },
    { multiplicity := 5, heckeAwayTrace := 0, satakeParam := asymmetricRankThreeUnitaryPair.2 }]

/-- In `asymmetricRankThreeSpectrum`, idempotent isolation yields degree-`1` spectral trace
`2 * (1 + 2 + 6) = 18` and degree-`0` dimension `2 * 3 = 6`. -/
theorem satakeSpectralSum_asymmetricRankThreeSpectrum :
    satakeSpectralSum asymmetricRankThreeSpectrum 1 = 18 ∧
    satakeSpectralSum asymmetricRankThreeSpectrum 0 = 6 := by
  have hj₀ : (asymmetricRankThreeSpectrum 0).heckeAwayTrace = 1 := rfl
  have h_other : ∀ j : Fin 2, j ≠ 0 → (asymmetricRankThreeSpectrum j).heckeAwayTrace = 0 := by
    intro j hj_ne
    fin_cases j
    · exact False.elim (hj_ne rfl)
    · rfl
  refine ⟨?_, ?_⟩
  · rw [satakeSpectralSum_eq_single_of_idempotent asymmetricRankThreeSpectrum 0 hj₀ h_other 1]
    unfold asymmetricRankThreeSpectrum asymmetricRankThreeUnitaryPair asymmetricRankThreeLeft
      UnramifiedSatakeParam.satakePowerTrace
    rw [Fin.sum_univ_three]
    norm_num
  · rw [satakeSpectralSum_zero_of_idempotent asymmetricRankThreeSpectrum 0 hj₀ h_other]
    unfold asymmetricRankThreeSpectrum
    norm_num

/-- Sharpness Counterexample 1 (left parameter): rank-2 Satake parameter `![1, 2]` over `ℚ`. -/
def nonPolarizedRankTwoLeft : UnramifiedSatakeParam ℚ 2 :=
  selfDualRankTwoSatake 2 (by norm_num)

/-- Sharpness Counterexample 1 (right parameter): rank-2 Satake parameter `![1, 5]` over `ℚ`. -/
def nonPolarizedRankTwoRight : UnramifiedSatakeParam ℚ 2 :=
  selfDualRankTwoSatake 5 (by norm_num)

/-- Sharpness of polarization (universal failure): for `![1, 2]` and `![1, 5]`, there exists no
weight scalar `q : ℚ` for which `IsPolarizedConjugateSelfDual` holds. -/
theorem not_isPolarizedConjugateSelfDual_nonPolarizedRankTwo (q : ℚ) :
    ¬ IsPolarizedConjugateSelfDual nonPolarizedRankTwoLeft nonPolarizedRankTwoRight q := by
  rintro ⟨σ, hσ⟩
  have h0 := hσ 0
  have h1 := hσ 1
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with hσ0 | hσ0
  · rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with hσ1 | hσ1
    · exact Fin.zero_ne_one (σ.injective (hσ0.trans hσ1.symm))
    · rw [hσ0] at h0
      rw [hσ1] at h1
      change (1 : ℚ) = q * (1 : ℚ)⁻¹ at h0
      change (5 : ℚ) = q * (2 : ℚ)⁻¹ at h1
      have hq : q = 1 := by
        calc
          q = q * (1 : ℚ)⁻¹ := by norm_num
          _ = 1 := h0.symm
      rw [hq] at h1
      norm_num at h1
  · rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with hσ1 | hσ1
    · rw [hσ0] at h0
      rw [hσ1] at h1
      change (1 : ℚ) = q * (2 : ℚ)⁻¹ at h0
      change (5 : ℚ) = q * (1 : ℚ)⁻¹ at h1
      have hq : q = 5 := by
        calc
          q = q * (1 : ℚ)⁻¹ := by norm_num
          _ = 5 := h1.symm
      rw [hq] at h0
      norm_num at h0
    · exact Fin.zero_ne_one (σ.injective (hσ0.trans hσ1.symm))

/-- Sharpness of polarization (explicit degree-`1` trace-duality failure): the unpolarized pair
`![1, 2]` and `![1, 5]` violates `satakePowerTrace` duality at `r = 1` for weight `qWeight = 2`
(`6 ≠ 3`). -/
theorem nonPolarizedRankTwo_satakePowerTrace_ne :
    nonPolarizedRankTwoRight.satakePowerTrace 1 ≠
      (2 : ℚ) ^ 1 * nonPolarizedRankTwoLeft.contragredient.satakePowerTrace 1 := by
  unfold nonPolarizedRankTwoRight nonPolarizedRankTwoLeft selfDualRankTwoSatake
    UnramifiedSatakeParam.satakePowerTrace UnramifiedSatakeParam.contragredient
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- Sharpness Counterexample 2 (spectrum): a two-constituent rank-2 rational spectrum `![1, 2]` and
`![1, 3]` where both constituents have `multiplicity = 1` and unseparated away-from-`p` Hecke trace
`heckeAwayTrace = 1`. -/
def unseparatedRankTwoSpectrum : Fin 2 → DiscreteSpectralConstituent ℚ 2 :=
  ![{ multiplicity := 1, heckeAwayTrace := 1
      satakeParam := selfDualRankTwoSatake 2 (by norm_num) },
    { multiplicity := 1, heckeAwayTrace := 1
      satakeParam := selfDualRankTwoSatake 3 (by norm_num) }]

/-- Sharpness of idempotent Hecke separation: there exists a two-constituent rank-2 spectrum with
positive multiplicities and unseparated away-from-`p` Hecke traces (`heckeAwayTrace = 1` on every
constituent) whose degree-`1` spectral sum (`7`) strictly differs from the isolated single
constituent multiplicity trace (`3` or `4`) of each constituent `j₀`. -/
theorem exists_unseparated_hecke_spectralSum_ne_single :
    ∃ spec : Fin 2 → DiscreteSpectralConstituent ℚ 2,
      (∀ j : Fin 2, (spec j).heckeAwayTrace = 1) ∧
      (∀ j : Fin 2, 0 < (spec j).multiplicity) ∧
      ∀ j₀ : Fin 2,
        satakeSpectralSum spec 1 ≠
          ((spec j₀).multiplicity : ℚ) * (spec j₀).satakeParam.satakePowerTrace 1 := by
  refine ⟨unseparatedRankTwoSpectrum, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · rfl
    · rfl
  · intro j
    fin_cases j
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
  · have h_sum : satakeSpectralSum unseparatedRankTwoSpectrum 1 = 7 := by
      unfold satakeSpectralSum unseparatedRankTwoSpectrum
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [satakePowerTrace_selfDualRankTwoSatake 2 (by norm_num) 1,
        satakePowerTrace_selfDualRankTwoSatake 3 (by norm_num) 1]
      norm_num
    intro j₀
    rw [h_sum]
    fin_cases j₀
    · change (7 : ℚ) ≠ (1 : ℚ) * (selfDualRankTwoSatake 2 (by norm_num)).satakePowerTrace 1
      rw [satakePowerTrace_selfDualRankTwoSatake 2 (by norm_num) 1]
      norm_num
    · change (7 : ℚ) ≠ (1 : ℚ) * (selfDualRankTwoSatake 3 (by norm_num)).satakePowerTrace 1
      rw [satakePowerTrace_selfDualRankTwoSatake 3 (by norm_num) 1]
      norm_num

end ConcreteProducersAndSharpness

end NumberTheory.KottwitzShinTrace

end
