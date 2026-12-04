module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Quotient
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Endoscopic Classification and Standard-Sign Base Change for Quasi-Split Unitary `U(n)`

Algebraic, representation-theoretic, and combinatoric foundations for C. P. Mok's endoscopic
classification of discrete automorphic representations of quasi-split unitary groups `U(n)` with
respect to quadratic CM extensions `E / F` and quadratic base change to conjugate self-dual
isobaric automorphic representations of `GL_n(𝔸_E)`:

1. **Arbitrary-rank unitary parity signs and contragredient Satake duality on `GL_n`**:
   standard parity sign `stdParitySign n = (-1)^(n - 1)` (`+1` for odd `n`, `-1` for even `n ≥ 1`),
   `κ`-twisted parity sign `twistedParitySign n = -stdParitySign n`, rank-complement shift
   `stdParitySign d * (-1)^(n - d) = stdParitySign n`, reversed contragredient Satake involution
   `dualSatake n α i = (α (Fin.rev i))⁻¹`, central-character inversion, and `IsDualFixed`.
2. **Unramified Satake Euler polynomials, diagonal Frobenius matrices, and `J_n`-intertwining**:
   `satakePoly n α`, Weyl `S_n`-invariance, reciprocal characteristic-polynomial identity
   `u^n * (satakePoly n α).eval (u⁻¹) = (charpoly (frobDiagGL n α)).eval u`, contragredient
   functional equation, and anti-diagonal `antiDiagJ n R` (`antiDiagGL n R`) intertwining
   `Matrix.GeneralLinearGroup.inverseTranspose` with `dualSatake n`.
3. **Mok's global discrete endoscopic parameters `ψ = ⊞ (Π_k, b_k)` and parity-twist defect**:
   simple constituents `MokSummand` with `blockRank`, Mok's sign-compatibility predicate
   `IsMokSummand`, global discrete and generic parameter predicates `IsMokDiscrete` and
   `IsMokGeneric`, and the **Endoscopic Parity-Twist Defect Theorem** proving
   `(dims.map (fun d ↦ (-1)^(d - 1))).prod = (-1)^(n - dims.length)`.
4. **Centralizer component group `S_ψ ≃ (ℤ / 2ℤ)^(r - 1)` and Arthur-Kottwitz multiplicity**:
   diagonal centralizer line `diagCentralizerSub r` (`finrank = 1`), component quotient
   `mokComponentQuot r` (`finrank = r - 1`, `card = 2^(r - 1)`), descended sign functionals
   `evenSignFunctional`, and character orthogonality for `arthurMultiplicitySum` and
   `quotMultiplicitySum` via fixed-point-free coordinate involutions.
5. **Closed multi-place ground realizations (`n = 2, 3, 4` over `ℚ` and `ZMod 13`) and sharpness**:
   explicit unit realizations, discrete/generic/Speh Mok parameters, component characters, and four
   sharpness counterexamples.

## References

* C. P. Mok (2015), *Endoscopic classification of representations of quasi-split unitary groups*,
  Mem. Amer. Math. Soc. **235**, no. 1108, Theorems 2.5.1 and 2.5.2.
* J.-P. Labesse (2011), *Changement de base CM et séries discrètes*, in *On Certain L-Functions*,
  Clay Math. Proc. **13**, Amer. Math. Soc. / Int. Press, pp. 429-470.
* S. W. Shin (2011), *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173**, no. 3, pp. 1645-1741, Section 5.
-/

@[expose] public section

open Matrix Polynomial

namespace NumberTheory.Automorphic.MokEndoscopClass

/-! ### 1. Unitary base-change parity signs and contragredient Satake duality on `GL_n` -/

/-- Standard unitary base-change parity sign `(-1)^(n - 1)` governing untwisted quadratic base
change from quasi-split `U(n)` to conjugate self-dual representations of `GL_n(𝔸_E)`. -/
def stdParitySign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n - 1)

/-- `κ`-twisted unitary base-change parity sign `-stdParitySign n` (`= (-1)^n` for `1 ≤ n`),
governing conjugate-duality parity after shifting by a conjugate-symplectic Hecke character `κ`. -/
def twistedParitySign (n : ℕ) : ℤ := -stdParitySign n
/-- Explicit power formula for `stdParitySign n` when `1 ≤ n`. -/
theorem stdParitySign_def {n : ℕ} (hn : 1 ≤ n) : stdParitySign n = (-1 : ℤ) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => rfl
/-- At rank `n = 1`, `stdParitySign 1 = 1`. -/
@[scoped simp] theorem stdParitySign_one : stdParitySign 1 = 1 := rfl
/-- At rank `n = 2`, `stdParitySign 2 = -1` (conjugate-symplectic). -/
@[scoped simp] theorem stdParitySign_two : stdParitySign 2 = -1 := rfl
/-- At rank `n = 3`, `stdParitySign 3 = 1` (conjugate-orthogonal). -/
@[scoped simp] theorem stdParitySign_three : stdParitySign 3 = 1 := rfl
/-- At rank `n = 4`, `stdParitySign 4 = -1` (conjugate-symplectic). -/
@[scoped simp] theorem stdParitySign_four : stdParitySign 4 = -1 := rfl
/-- For every `n : ℕ`, `stdParitySign n ^ 2 = 1`. -/
@[scoped simp] theorem stdParitySign_sq (n : ℕ) : stdParitySign n ^ 2 = 1 := by
  rw [stdParitySign, ← pow_mul, mul_comm, pow_mul]
  norm_num
/-- Multiplicative self-inverse identity `stdParitySign n * stdParitySign n = 1`. -/
theorem stdParitySign_mul_self (n : ℕ) : stdParitySign n * stdParitySign n = 1 := by
  rw [← sq]
  exact stdParitySign_sq n
/-- The standard unitary parity sign is never zero. -/
theorem stdParitySign_ne_zero (n : ℕ) : stdParitySign n ≠ 0 := by
  intro h0
  have hsq : stdParitySign n ^ 2 = 1 := stdParitySign_sq n
  rw [h0] at hsq
  norm_num at hsq
/-- Dichotomy: `stdParitySign n` takes values exclusively in `{1, -1}`. -/
theorem stdParitySign_eq_one_or_neg_one (n : ℕ) : stdParitySign n = 1 ∨ stdParitySign n = -1 :=
  sq_eq_one_iff.mp (stdParitySign_sq n)
/-- When `n` is odd, `stdParitySign n = 1` (untwisted base change is conjugate-orthogonal). -/
theorem stdParitySign_of_odd {n : ℕ} (hn : Odd n) : stdParitySign n = 1 := by
  rcases hn with ⟨k, rfl⟩
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [stdParitySign, hsub]
  exact Even.neg_one_pow ⟨k, by omega⟩
/-- When `1 ≤ n` and `Even n`, `stdParitySign n = -1` (conjugate-symplectic). -/
theorem stdParitySign_of_even {n : ℕ} (hn1 : 1 ≤ n) (hne : Even n) : stdParitySign n = -1 := by
  rcases hne with ⟨k, rfl⟩
  have hsub : k + k - 1 = 2 * (k - 1) + 1 := by omega
  rw [stdParitySign, hsub]
  exact Odd.neg_one_pow ⟨k - 1, rfl⟩
/-- For `1 ≤ n`, `stdParitySign n = 1` if and only if `Odd n`. -/
theorem stdParitySign_eq_one_iff_odd {n : ℕ} (hn : 1 ≤ n) : stdParitySign n = 1 ↔ Odd n := by
  refine ⟨fun hs ↦ ?_, stdParitySign_of_odd⟩
  rcases Nat.even_or_odd n with he | ho
  · have hneg : stdParitySign n = -1 := stdParitySign_of_even hn he
    omega
  · exact ho
/-- For `1 ≤ n`, `stdParitySign n = -1` if and only if `Even n`. -/
theorem stdParitySign_eq_neg_one_iff_even {n : ℕ} (hn : 1 ≤ n) : stdParitySign n = -1 ↔ Even n := by
  refine ⟨fun hs ↦ ?_, stdParitySign_of_even hn⟩
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · have hpos : stdParitySign n = 1 := stdParitySign_of_odd ho
    omega
/-- Incrementing rank `n ≥ 1` by `1` negates `stdParitySign`. -/
theorem stdParitySign_succ {n : ℕ} (hn : 1 ≤ n) : stdParitySign (n + 1) = -stdParitySign n := by
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [stdParitySign, stdParitySign, hsub, pow_succ]
  ring
/-- Shifting rank `n ≥ 1` by `2` preserves `stdParitySign`. -/
theorem stdParitySign_add_two {n : ℕ} (hn : 1 ≤ n) : stdParitySign (n + 2) = stdParitySign n := by
  have hn1 : 1 ≤ n + 1 := by omega
  rw [show n + 2 = (n + 1) + 1 by omega, stdParitySign_succ hn1, stdParitySign_succ hn, neg_neg]
/-- **Rank-complement parity shift**: for `1 ≤ d` and `d ≤ n`, `stdParitySign d * (-1)^(n - d)`
recovers `stdParitySign n`, governing Mok's `κ^(n - n_k)` endoscopic `L`-embedding shift. -/
theorem stdParitySign_complement_shift {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    stdParitySign d * (-1 : ℤ) ^ (n - d) = stdParitySign n := by
  rw [stdParitySign, stdParitySign, ← pow_add, show d - 1 + (n - d) = n - 1 by omega]
/-- Definitional unfolding of `twistedParitySign`. -/
theorem twistedParitySign_def (n : ℕ) : twistedParitySign n = -stdParitySign n := rfl
/-- At rank `n = 1`, `twistedParitySign 1 = -1`. -/
@[scoped simp] theorem twistedParitySign_one : twistedParitySign 1 = -1 := rfl
/-- At rank `n = 2`, `twistedParitySign 2 = 1`, restoring conjugate-orthogonal compatibility. -/
@[scoped simp] theorem twistedParitySign_two : twistedParitySign 2 = 1 := rfl
/-- At rank `n = 3`, `twistedParitySign 3 = -1`. -/
@[scoped simp] theorem twistedParitySign_three : twistedParitySign 3 = -1 := rfl
/-- At rank `n = 4`, `twistedParitySign 4 = 1`. -/
@[scoped simp] theorem twistedParitySign_four : twistedParitySign 4 = 1 := rfl
/-- Explicit power formula `twistedParitySign n = (-1)^n` for `1 ≤ n`. -/
theorem twistedParitySign_eq_pow {n : ℕ} (hn : 1 ≤ n) : twistedParitySign n = (-1 : ℤ) ^ n := by
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hn_eq, pow_succ]
  rw [twistedParitySign, stdParitySign]
  ring
/-- The square of `twistedParitySign n` equals `1`. -/
@[scoped simp] theorem twistedParitySign_sq (n : ℕ) : twistedParitySign n ^ 2 = 1 := by
  rw [twistedParitySign, neg_sq]
  exact stdParitySign_sq n
/-- When `1 ≤ n` and `Even n`, `twistedParitySign n = 1`. -/
theorem twistedParitySign_of_even {n : ℕ} (hn1 : 1 ≤ n) (hne : Even n) :
    twistedParitySign n = 1 := by
  rw [twistedParitySign, stdParitySign_of_even hn1 hne]
  norm_num
/-- When `Odd n`, `twistedParitySign n = -1`. -/
theorem twistedParitySign_of_odd {n : ℕ} (hn : Odd n) : twistedParitySign n = -1 := by
  rw [twistedParitySign, stdParitySign_of_odd hn]
/-- Standard and `κ`-twisted parity signs sum to `0` and never coincide. -/
theorem stdParitySign_ne_twistedParitySign (n : ℕ) : stdParitySign n ≠ twistedParitySign n := by
  intro heq
  have hnz : stdParitySign n ≠ 0 := stdParitySign_ne_zero n
  rw [twistedParitySign] at heq
  omega
/-- Reversed contragredient Satake parameter `(α_0, …, α_{n-1}) ↦ (α_{n-1}⁻¹, …, α_0⁻¹)` on
`Fin n → Rˣ`, representing the unramified Borel-orbit parameter of `Π^\vee` at a split place. -/
def dualSatake (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) : Fin n → Rˣ :=
  fun i ↦ (α (Fin.rev i))⁻¹
/-- Predicate asserting that an unramified `GL_n` Satake parameter `α : Fin n → Rˣ` is fixed under
reversed contragredient duality `dualSatake n α = α` (as occurs at unramified inert base change). -/
def IsDualFixed (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) : Prop :=
  dualSatake n α = α
/-- Coordinate evaluation of `dualSatake n α` at `i : Fin n`. -/
@[scoped simp] theorem dualSatake_apply (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (i : Fin n) : dualSatake n α i = (α (Fin.rev i))⁻¹ := rfl
/-- Strict involutivity: applying `dualSatake n` twice recovers `α`. -/
@[scoped simp] theorem dualSatake_involutive (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    dualSatake n (dualSatake n α) = α := by
  ext i
  simp [Fin.rev_rev]
/-- `dualSatake n` is injective on `Fin n → Rˣ`. -/
theorem dualSatake_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (dualSatake n (R := R)) :=
  Function.Involutive.injective (dualSatake_involutive n)
/-- `dualSatake n` is surjective on `Fin n → Rˣ`. -/
theorem dualSatake_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (dualSatake n (R := R)) :=
  Function.Involutive.surjective (dualSatake_involutive n)
/-- Symmetry equivalence `dualSatake n α = β ↔ α = dualSatake n β`. -/
theorem dualSatake_eq_iff (n : ℕ) {R : Type*} [CommRing R] (α β : Fin n → Rˣ) :
    dualSatake n α = β ↔ α = dualSatake n β :=
  ⟨fun h ↦ by rw [← h, dualSatake_involutive], fun h ↦ by rw [h, dualSatake_involutive]⟩
/-- The trivial unramified Satake parameter `1 : Fin n → Rˣ` is fixed by `dualSatake n`. -/
@[scoped simp] theorem dualSatake_one_param (n : ℕ) {R : Type*} [CommRing R] :
    dualSatake n (1 : Fin n → Rˣ) = 1 := by
  ext i
  simp
/-- Pointwise multiplicativity of `dualSatake n` over a commutative ring `R`. -/
theorem dualSatake_mul (n : ℕ) {R : Type*} [CommRing R] (α β : Fin n → Rˣ) :
    dualSatake n (α * β) = dualSatake n α * dualSatake n β := by
  ext i
  simp [mul_comm]
/-- Compatibility of `dualSatake n` with pointwise inversion on `Fin n → Rˣ`. -/
theorem dualSatake_inv (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    dualSatake n α⁻¹ = (dualSatake n α)⁻¹ := by
  ext i
  simp
/-- Compatibility of `dualSatake n` with Frobenius powers `α ^ m`. -/
theorem dualSatake_pow (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) (m : ℕ) :
    dualSatake n (α ^ m) = dualSatake n α ^ m := by
  ext i
  simp [inv_pow]
/-- **Central-character inversion**: `∏ i, dualSatake n α i = (∏ i, α i)⁻¹`. -/
theorem prod_dualSatake (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (∏ i : Fin n, dualSatake n α i) = (∏ i : Fin n, α i)⁻¹ := by
  calc
    (∏ i : Fin n, dualSatake n α i) = ∏ i : Fin n, (α (Fin.revPerm i))⁻¹ := rfl
    _ = ∏ i : Fin n, (α i)⁻¹ := Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ (α i)⁻¹)
    _ = (∏ i : Fin n, α i)⁻¹ := by simp [Finset.prod_inv_distrib]
/-- **Trace of contragredient Satake parameter**: `∑ i, dualSatake n α i = ∑ i, (α i)⁻¹` in `R`. -/
theorem sum_coe_dualSatake (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (∑ i : Fin n, (dualSatake n α i : R)) = ∑ i : Fin n, (((α i)⁻¹ : Rˣ) : R) :=
  Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ (((α i)⁻¹ : Rˣ) : R))
/-- Unfolding characterization of `IsDualFixed n α`. -/
theorem isDualFixed_iff (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    IsDualFixed n α ↔ ∀ i : Fin n, (α (Fin.rev i))⁻¹ = α i := by
  rw [IsDualFixed, funext_iff]
  rfl
/-- If `α` is fixed by `dualSatake n`, then `(∏ i, α i)^2 = 1` in `Rˣ`. -/
theorem prod_sq_eq_one_of_isDualFixed {n : ℕ} {R : Type*} [CommRing R]
    {α : Fin n → Rˣ} (hα : IsDualFixed n α) : (∏ i : Fin n, α i) ^ 2 = 1 := by
  have hprod : (∏ i : Fin n, dualSatake n α i) = (∏ i : Fin n, α i)⁻¹ := prod_dualSatake n α
  rw [hα] at hprod
  rw [sq]
  exact mul_eq_one_iff_eq_inv.mpr hprod
/-- In odd rank `2 * m + 1`, any `dualSatake`-fixed parameter `α` satisfies `(α_m)^2 = 1` at the
middle coordinate `m`. -/
theorem mid_sq_eq_one_of_isDualFixed_odd (m : ℕ) {R : Type*} [CommRing R]
    {α : Fin (2 * m + 1) → Rˣ} (hα : IsDualFixed (2 * m + 1) α) :
    (α ⟨m, by omega⟩) ^ 2 = 1 := by
  let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
  have hrev : Fin.rev mid = mid := by
    ext
    simp [mid, Fin.val_rev]
    omega
  have hmid : (α (Fin.rev mid))⁻¹ = α mid := congrFun hα mid
  rw [hrev] at hmid
  rw [sq]
  exact mul_eq_one_iff_eq_inv.mpr hmid.symm

/-! ### 2. Unramified Satake polynomial, diagonal Frobenius in `GL_n`, and `J_n`-intertwining -/

/-- Degree-`n` unramified local Satake Euler polynomial `∏ i, (1 - α_i X)` in `R[X]`. -/
noncomputable def satakePoly (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) : Polynomial R :=
  ∏ i : Fin n, (1 - Polynomial.C (α i : R) * Polynomial.X)
/-- Diagonal Frobenius element `diag(α_0, …, α_{n-1})` in `Matrix.GeneralLinearGroup (Fin n) R`. -/
def frobDiagGL (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) : Matrix.GeneralLinearGroup (Fin n) R :=
  TauCeti.diagGL α
/-- Anti-diagonal reversal permutation element `J_n` in `Matrix.GeneralLinearGroup (Fin n) R`. -/
def antiDiagGL (n : ℕ) (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin n) R :=
  TauCeti.permutationGL (k := R) Fin.revPerm
/-- Underlying `n × n` anti-diagonal involution matrix `J_n` with `(i, j)`-entry `1` iff
`Fin.rev i = j`. -/
def antiDiagJ (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  (antiDiagGL n R).val
/-- Definitional unfolding of `satakePoly n α`. -/
theorem satakePoly_def (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    satakePoly n α = ∏ i : Fin n, (1 - Polynomial.C (α i : R) * Polynomial.X) := rfl
/-- Evaluating `satakePoly n α` at `x : R` yields `∏ i, (1 - α_i * x)`. -/
@[scoped simp] theorem eval_satakePoly (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (x : R) :
    (satakePoly n α).eval x = ∏ i : Fin n, (1 - (α i : R) * x) := by
  rw [satakePoly, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp
/-- Constant-value normalization `(satakePoly n α).eval 0 = 1`. -/
@[scoped simp] theorem eval_zero_satakePoly (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (satakePoly n α).eval 0 = 1 := by simp
/-- Constant coefficient `(satakePoly n α).coeff 0 = 1`. -/
@[scoped simp] theorem coeff_zero_satakePoly (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (satakePoly n α).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_satakePoly]
/-- Over a nontrivial commutative ring `R`, `satakePoly n α` is nonzero. -/
theorem satakePoly_ne_zero (n : ℕ) {R : Type*} [CommRing R] [Nontrivial R] (α : Fin n → Rˣ) :
    satakePoly n α ≠ 0 := by
  intro h0
  have hev : (satakePoly n α).eval 0 = 1 := eval_zero_satakePoly n α
  rw [h0, Polynomial.eval_zero] at hev
  exact zero_ne_one hev

private theorem natDegree_linear_factor_le {R : Type*} [CommRing R] (a : R) :
    (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le 1 (Polynomial.C a * Polynomial.X)).trans ?_
  rw [Polynomial.natDegree_one, Nat.zero_max]
  exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le
/-- The `natDegree` of the rank-`n` unramified Satake polynomial is at most `n`. -/
theorem natDegree_satakePoly_le (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (satakePoly n α).natDegree ≤ n := by
  have hprod : (satakePoly n α).natDegree ≤
      ∑ i : Fin n, (1 - Polynomial.C (α i : R) * Polynomial.X).natDegree := by
    rw [satakePoly]
    exact Polynomial.natDegree_prod_le Finset.univ
      (fun i : Fin n ↦ 1 - Polynomial.C (α i : R) * Polynomial.X)
  have hsum : (∑ i : Fin n, (1 - Polynomial.C (α i : R) * Polynomial.X).natDegree) ≤
      ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ natDegree_linear_factor_le (α i : R)
  have hcard : (∑ _i : Fin n, 1) = n := by simp
  omega
/-- The `WithBot ℕ`-valued degree of `satakePoly n α` is at most `n`. -/
theorem degree_satakePoly_le (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (satakePoly n α).degree ≤ (n : WithBot ℕ) :=
  Polynomial.degree_le_of_natDegree_le (natDegree_satakePoly_le n α)
/-- **Weyl-group `S_n` permutation invariance**: permuting Satake coordinates by any
`σ : Equiv.Perm (Fin n)` leaves `satakePoly n α` unchanged. -/
theorem satakePoly_comp_perm (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (σ : Equiv.Perm (Fin n)) :
    satakePoly n (α ∘ σ) = satakePoly n α :=
  Equiv.prod_comp σ (fun i : Fin n ↦ 1 - Polynomial.C (α i : R) * Polynomial.X)
/-- Rewriting `satakePoly n (dualSatake n α)` directly over unreversed inverse eigenvalues. -/
theorem satakePoly_dualSatake (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    satakePoly n (dualSatake n α) =
      ∏ i : Fin n, (1 - Polynomial.C (((α i)⁻¹ : Rˣ) : R) * Polynomial.X) :=
  Equiv.prod_comp Fin.revPerm
    (fun i : Fin n ↦ 1 - Polynomial.C (((α i)⁻¹ : Rˣ) : R) * Polynomial.X)
/-- Underlying matrix of `frobDiagGL n α` is `Matrix.diagonal (fun i ↦ (α i : R))`. -/
@[scoped simp] theorem frobDiagGL_val (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    (frobDiagGL n α).val = Matrix.diagonal (fun i ↦ (α i : R)) :=
  TauCeti.diagGL_coe α
/-- Entry formula for `frobDiagGL n α`. -/
theorem frobDiagGL_apply (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (i j : Fin n) :
    (frobDiagGL n α).val i j = if i = j then (α i : R) else 0 := by
  rw [frobDiagGL_val, Matrix.diagonal_apply]
/-- `frobDiagGL n` sends the trivial parameter `1` to `1` in `GL_n(R)`. -/
@[scoped simp] theorem frobDiagGL_one (n : ℕ) {R : Type*} [CommRing R] :
    frobDiagGL n (1 : Fin n → Rˣ) = 1 :=
  map_one TauCeti.diagGL
/-- Multiplicativity of `frobDiagGL n` with respect to pointwise Satake multiplication. -/
theorem frobDiagGL_mul (n : ℕ) {R : Type*} [CommRing R] (α β : Fin n → Rˣ) :
    frobDiagGL n (α * β) = frobDiagGL n α * frobDiagGL n β :=
  map_mul TauCeti.diagGL α β
/-- Inversion compatibility `frobDiagGL n α⁻¹ = (frobDiagGL n α)⁻¹`. -/
theorem frobDiagGL_inv (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    frobDiagGL n α⁻¹ = (frobDiagGL n α)⁻¹ :=
  map_inv TauCeti.diagGL α
/-- `frobDiagGL n` is injective on `Fin n → Rˣ`. -/
theorem frobDiagGL_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (frobDiagGL n (R := R)) :=
  TauCeti.diagGL_injective
/-- Trace of `frobDiagGL n α` equals `∑ i, α_i`. -/
@[scoped simp] theorem trace_frobDiagGL (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    Matrix.trace (frobDiagGL n α).val = ∑ i : Fin n, (α i : R) := by
  rw [frobDiagGL_val, Matrix.trace_diagonal]
/-- Determinant of `frobDiagGL n α` equals `∏ i, α_i`. -/
@[scoped simp] theorem det_frobDiagGL (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    Matrix.det (frobDiagGL n α).val = ∏ i : Fin n, (α i : R) := by
  rw [frobDiagGL_val, Matrix.det_diagonal]
/-- Product of determinants of `frobDiagGL n (dualSatake n α)` and `frobDiagGL n α` equals `1`. -/
theorem det_frobDiagGL_dualSatake_mul (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    Matrix.det (frobDiagGL n (dualSatake n α)).val * Matrix.det (frobDiagGL n α).val = 1 := by
  rw [det_frobDiagGL, det_frobDiagGL]
  have hrev : (∏ i : Fin n, (dualSatake n α i : R)) =
      ∏ i : Fin n, (((α i)⁻¹ : Rˣ) : R) :=
    Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ (((α i)⁻¹ : Rˣ) : R))
  rw [hrev, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ Units.inv_mul (α i)
/-- Characteristic polynomial of `frobDiagGL n α` is `∏ i, (X - C α_i)`. -/
theorem charpoly_frobDiagGL (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    Matrix.charpoly (frobDiagGL n α).val =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i : R)) := by
  rw [frobDiagGL_val, Matrix.charpoly_diagonal]
/-- Pointwise evaluation of `Matrix.charpoly (frobDiagGL n α).val`. -/
theorem eval_charpoly_frobDiagGL (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) (x : R) :
    (Matrix.charpoly (frobDiagGL n α).val).eval x = ∏ i : Fin n, (x - (α i : R)) := by
  rw [charpoly_frobDiagGL, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp
/-- **Reciprocal Satake–characteristic polynomial identity**: for every unit `u : Rˣ`,
`u^n * P_α(u⁻¹) = det(u I_n - Frob_α)`. -/
theorem unit_pow_mul_eval_satakePoly_eq_charpoly (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (u : Rˣ) :
    (u : R) ^ n * (satakePoly n α).eval (((u⁻¹ : Rˣ) : R)) =
      (Matrix.charpoly (frobDiagGL n α).val).eval (u : R) := by
  rw [eval_satakePoly, eval_charpoly_frobDiagGL]
  have hpow : ((u : R) ^ n) = ∏ _i : Fin n, (u : R) := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
  calc
    (u : R) * (1 - (α i : R) * ((u⁻¹ : Rˣ) : R))
        = (u : R) - (α i : R) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by ring
    _ = (u : R) - (α i : R) := by rw [hu, mul_one]
/-- **Contragredient Satake functional equation**: for every unit `u : Rˣ`,
`(∏ i, α_i) * P_{α^\vee}(u) = (-u)^n * P_α(u⁻¹)`. -/
theorem prod_mul_eval_satakePoly_dualSatake (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) (u : Rˣ) :
    (∏ i : Fin n, (α i : R)) * (satakePoly n (dualSatake n α)).eval (u : R) =
      (-(u : R)) ^ n * (satakePoly n α).eval (((u⁻¹ : Rˣ) : R)) := by
  rw [satakePoly_dualSatake, Polynomial.eval_prod, eval_satakePoly]
  have hpow : (-(u : R)) ^ n = ∏ _i : Fin n, (-(u : R)) := by simp
  rw [← Finset.prod_mul_distrib, hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hαi : (α i : R) * (((α i)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (α i)
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
  calc
    (α i : R) * (1 - Polynomial.C (((α i)⁻¹ : Rˣ) : R) * Polynomial.X).eval (u : R)
        = (α i : R) - ((α i : R) * (((α i)⁻¹ : Rˣ) : R)) * (u : R) := by
          simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          ring
    _ = (α i : R) - (u : R) := by rw [hαi, one_mul]
    _ = (α i : R) * ((u : R) * ((u⁻¹ : Rˣ) : R)) - (u : R) := by rw [hu, mul_one]
    _ = -(u : R) * (1 - (α i : R) * ((u⁻¹ : Rˣ) : R)) := by ring
/-- Coercion of `antiDiagGL n R` to `Matrix (Fin n) (Fin n) R` equals `antiDiagJ n R`. -/
@[scoped simp] theorem coe_antiDiagGL (n : ℕ) (R : Type*) [CommRing R] :
    ((antiDiagGL n R : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      antiDiagJ n R := rfl

private theorem revPerm_inv_eq (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
  ext i
  exact congrArg Fin.val (Fin.revPerm_symm ▸ rfl)
/-- Explicit entry formula for `antiDiagJ n R`: entry `(i, j)` is `1` when `Fin.rev i = j` and
`0` otherwise. -/
theorem antiDiagJ_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    antiDiagJ n R i j = if Fin.rev i = j then 1 else 0 := by
  rw [antiDiagJ, antiDiagGL, TauCeti.permutationGL_coe, revPerm_inv_eq]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
/-- `antiDiagGL n R` is an involution in `GL_n(R)`. -/
@[scoped simp] theorem antiDiagGL_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    antiDiagGL n R * antiDiagGL n R = 1 := by
  rw [antiDiagGL, ← map_mul]
  have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i
    simp [Fin.rev_rev]
  rw [hrev, map_one]
/-- Inverse of `antiDiagGL n R` equals `antiDiagGL n R` itself. -/
@[scoped simp] theorem antiDiagGL_inv (n : ℕ) (R : Type*) [CommRing R] :
    (antiDiagGL n R)⁻¹ = antiDiagGL n R :=
  inv_eq_of_mul_eq_one_right (antiDiagGL_mul_self n R)
/-- Matrix involution identity `antiDiagJ n R * antiDiagJ n R = 1`. -/
@[scoped simp] theorem antiDiagJ_mul_self (n : ℕ) (R : Type*) [CommRing R] :
    antiDiagJ n R * antiDiagJ n R = 1 :=
  congrArg Units.val (antiDiagGL_mul_self n R)
/-- Symmetry of the anti-diagonal matrix `(antiDiagJ n R)ᵀ = antiDiagJ n R`. -/
@[scoped simp] theorem antiDiagJ_transpose (n : ℕ) (R : Type*) [CommRing R] :
    (antiDiagJ n R).transpose = antiDiagJ n R := by
  ext i j
  rw [Matrix.transpose_apply, antiDiagJ_apply, antiDiagJ_apply]
  have hiff : (Fin.rev j = i) ↔ (Fin.rev i = j) :=
    ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
  simp [hiff]
/-- Determinant of `antiDiagJ n R` equals `(-1)^(n.choose 2)`. -/
theorem det_antiDiagJ (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.det (antiDiagJ n R) = (-1 : R) ^ n.choose 2 := by
  rw [antiDiagJ, antiDiagGL, TauCeti.permutationGL_coe, revPerm_inv_eq]
  rw [Matrix.det_permutation, Fin.sign_revPerm]
  simp
/-- **Arbitrary-rank `J_n`-contragredient intertwining in `GL_n(R)`**: conjugating the inverse
transpose of `frobDiagGL n α` by `antiDiagGL n R` produces `frobDiagGL n (dualSatake n α)`. -/
theorem antiDiagGL_conj_inverseTranspose_frobDiagGL (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) :
    antiDiagGL n R * Matrix.GeneralLinearGroup.inverseTranspose (frobDiagGL n α) *
        (antiDiagGL n R)⁻¹ = frobDiagGL n (dualSatake n α) := by
  rw [frobDiagGL, TauCeti.inverseTranspose_diagGL, antiDiagGL]
  rw [TauCeti.permutationGL_mul_diagGL_mul_inv, revPerm_inv_eq]
  rfl
/-- Matrix-level form: `J_n * (Frob_α)⁻ᵀ * J_n = Frob_{dualSatake n α}`. -/
theorem antiDiagJ_mul_invTranspose_mul_antiDiagJ (n : ℕ) {R : Type*} [CommRing R]
    (α : Fin n → Rˣ) :
    antiDiagJ n R * (Matrix.GeneralLinearGroup.inverseTranspose (frobDiagGL n α)).val *
        antiDiagJ n R = (frobDiagGL n (dualSatake n α)).val := by
  have hgl := antiDiagGL_conj_inverseTranspose_frobDiagGL n α
  rw [antiDiagGL_inv] at hgl
  exact congrArg Units.val hgl
/-- Trace of `frobDiagGL n (dualSatake n α)` equals the trace of `(frobDiagGL n α)⁻ᵀ`. -/
theorem trace_frobDiagGL_dualSatake (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    Matrix.trace (frobDiagGL n (dualSatake n α)).val =
      Matrix.trace (Matrix.GeneralLinearGroup.inverseTranspose (frobDiagGL n α)).val := by
  rw [← antiDiagJ_mul_invTranspose_mul_antiDiagJ]
  rw [Matrix.trace_mul_comm (antiDiagJ n R * _), ← Matrix.mul_assoc, antiDiagJ_mul_self,
    Matrix.one_mul]
/-- Equivalence between `IsDualFixed n α` and `J_n`-contragredient fixedness of `frobDiagGL n α`. -/
theorem isDualFixed_iff_antiDiagGL_fixed (n : ℕ) {R : Type*} [CommRing R] (α : Fin n → Rˣ) :
    IsDualFixed n α ↔
      antiDiagGL n R * Matrix.GeneralLinearGroup.inverseTranspose (frobDiagGL n α) *
          (antiDiagGL n R)⁻¹ = frobDiagGL n α := by
  rw [antiDiagGL_conj_inverseTranspose_frobDiagGL, IsDualFixed]
  exact ⟨fun h ↦ by rw [h], fun h ↦ frobDiagGL_injective n R h⟩

/-! ### 3. Mok's global discrete parameters `ψ = ⊞ (Π_k, b_k)` and parity-twist defect -/

/-- A simple constituent `(Π_k, b_k)` in Mok's global endoscopic classification (Mok 2015,
Section 2.2 and Theorem 2.5.1), recording `cuspDim`, `arthurLen`, `selfDualSign ∈ {±1}`, and
cuspidal isomorphism-class identifier `labelId`. -/
structure MokSummand where
  /-- Rank `d_k` of the conjugate self-dual cuspidal representation `Π_k` on `GL_{d_k}(𝔸_E)`. -/
  cuspDim : ℕ
  /-- Dimension `b_k` of the irreducible algebraic `SL_2(ℂ)` factor in `Π_k ⊠ ν(b_k)`. -/
  arthurLen : ℕ
  /-- Conjugate self-duality sign `σ(Π_k) ∈ {1, -1}` in the Asai/Rankin-Selberg dichotomy. -/
  selfDualSign : ℤ
  /-- Integer identifier distinguishing non-isomorphic cuspidal representations. -/
  labelId : ℕ
/-- Extensionality for `MokSummand`. -/
@[scoped ext] theorem mokSummand_ext {s t : MokSummand}
    (hc : s.cuspDim = t.cuspDim) (ha : s.arthurLen = t.arthurLen)
    (hs : s.selfDualSign = t.selfDualSign) (hl : s.labelId = t.labelId) : s = t := by
  cases s
  cases t
  simp_all
/-- Block isobaric dimension `N_k = d_k * b_k` contributed by a simple constituent `s`. -/
def blockRank (s : MokSummand) : ℕ := s.cuspDim * s.arthurLen
/-- Total rank `∑_{k=1}^r d_k b_k` of a formal global parameter `ψ : List MokSummand`. -/
def totalBlockRank (ψ : List MokSummand) : ℕ := (ψ.map blockRank).sum
/-- **Mok's summand sign-compatibility predicate** (Mok 2015, Equation (2.2.4) and Theorem 2.5.1):
`1 ≤ d_k`, `1 ≤ b_k`, `σ_k^2 = 1`, and `σ_k * (-1)^(b_k - 1) = κSign * (-1)^(n - 1)`. -/
def IsMokSummand (κSign : ℤ) (n : ℕ) (s : MokSummand) : Prop :=
  1 ≤ s.cuspDim ∧ 1 ≤ s.arthurLen ∧ s.selfDualSign ^ 2 = 1 ∧
    s.selfDualSign * stdParitySign s.arthurLen = κSign * stdParitySign n
/-- **Mok's discrete global parameter predicate** `Ψ_2(U(n), κ)` (Mok 2015, Definition 2.2.2 and
Theorem 2.5.1): nonempty list of sign-compatible constituents of total rank `n` with pairwise
distinct `(cuspDim, selfDualSign, labelId)`. -/
def IsMokDiscrete (κSign : ℤ) (n : ℕ) (ψ : List MokSummand) : Prop :=
  ψ ≠ [] ∧ totalBlockRank ψ = n ∧ (∀ s ∈ ψ, IsMokSummand κSign n s) ∧
    ψ.Pairwise (fun s t ↦ (s.cuspDim, s.selfDualSign, s.labelId) ≠
      (t.cuspDim, t.selfDualSign, t.labelId))
/-- **Generic global parameter predicate** `Φ_{\mathrm{bdd}}(U(n), κ)` (`b_k = 1` for all `k`). -/
def IsMokGeneric (κSign : ℤ) (n : ℕ) (ψ : List MokSummand) : Prop :=
  IsMokDiscrete κSign n ψ ∧ ∀ s ∈ ψ, s.arthurLen = 1
/-- Evaluation of `blockRank` on an explicit `MokSummand` constructor. -/
@[scoped simp] theorem blockRank_mk (d b : ℕ) (σ : ℤ) (id : ℕ) :
    blockRank ⟨d, b, σ, id⟩ = d * b := rfl
/-- Total block rank of `[]` is `0`. -/
@[scoped simp] theorem totalBlockRank_nil : totalBlockRank [] = 0 := rfl
/-- Cons recursion for `totalBlockRank`. -/
@[scoped simp] theorem totalBlockRank_cons (s : MokSummand) (ψ : List MokSummand) :
    totalBlockRank (s :: ψ) = blockRank s + totalBlockRank ψ := by simp [totalBlockRank]
/-- Additivity of `totalBlockRank` under formal direct sum `ψ₁ ++ ψ₂`. -/
theorem totalBlockRank_append (ψ₁ ψ₂ : List MokSummand) :
    totalBlockRank (ψ₁ ++ ψ₂) = totalBlockRank ψ₁ + totalBlockRank ψ₂ := by
  simp [totalBlockRank, List.map_append, List.sum_append]
/-- Explicit power form of Mok's sign-compatibility law when `1 ≤ n`. -/
theorem isMokSummand_sign_pow {κSign : ℤ} {n : ℕ} {s : MokSummand}
    (hn : 1 ≤ n) (hs : IsMokSummand κSign n s) :
    1 ≤ s.arthurLen ∧
      s.selfDualSign * (-1 : ℤ) ^ (s.arthurLen - 1) = κSign * (-1 : ℤ) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => exact ⟨hs.2.1, hs.2.2.2⟩
/-- Every sign-compatible Mok summand has `1 ≤ blockRank s`. -/
theorem blockRank_pos_of_isMokSummand {κSign : ℤ} {n : ℕ} {s : MokSummand}
    (hs : IsMokSummand κSign n s) : 1 ≤ blockRank s :=
  Nat.mul_pos hs.1 hs.2.1
/-- The conjugate-duality sign of a Mok summand is either `+1` or `-1`. -/
theorem selfDualSign_cases_of_isMokSummand {κSign : ℤ} {n : ℕ} {s : MokSummand}
    (hs : IsMokSummand κSign n s) : s.selfDualSign = 1 ∨ s.selfDualSign = -1 :=
  sq_eq_one_iff.mp hs.2.2.1
/-- Existence of a compatible Mok summand forces `κSign^2 = 1`. -/
theorem kappaSign_sq_of_isMokSummand {κSign : ℤ} {n : ℕ} {s : MokSummand}
    (hs : IsMokSummand κSign n s) : κSign ^ 2 = 1 := by
  have hlaw := congrArg (· ^ 2) hs.2.2.2
  rw [mul_pow, mul_pow, hs.2.2.1, stdParitySign_sq, stdParitySign_sq, mul_one, mul_one] at hlaw
  exact hlaw.symm
/-- Mok's sign law uniquely determines `s.selfDualSign` from `κSign`, `n`, and `s.arthurLen`. -/
theorem selfDualSign_eq_of_isMokSummand {κSign : ℤ} {n : ℕ} {s : MokSummand}
    (hs : IsMokSummand κSign n s) :
    s.selfDualSign = κSign * stdParitySign n * stdParitySign s.arthurLen := by
  calc
    s.selfDualSign = s.selfDualSign * (stdParitySign s.arthurLen * stdParitySign s.arthurLen) := by
      rw [stdParitySign_mul_self, mul_one]
    _ = (s.selfDualSign * stdParitySign s.arthurLen) * stdParitySign s.arthurLen := by ring
    _ = κSign * stdParitySign n * stdParitySign s.arthurLen := by rw [hs.2.2.2]
/-- For odd Arthur `SL_2` length (`b_k` odd), `s.selfDualSign = κSign * stdParitySign n`. -/
theorem selfDualSign_of_odd_arthurLen {κSign : ℤ} {n : ℕ} {s : MokSummand}
    (hs : IsMokSummand κSign n s) (hb : Odd s.arthurLen) :
    s.selfDualSign = κSign * stdParitySign n := by
  rw [selfDualSign_eq_of_isMokSummand hs, stdParitySign_of_odd hb, mul_one]
/-- For even Arthur `SL_2` length (`b_k` even), `s.selfDualSign = -(κSign * stdParitySign n)`. -/
theorem selfDualSign_of_even_arthurLen {κSign : ℤ} {n : ℕ} {s : MokSummand}
    (hs : IsMokSummand κSign n s) (hb : Even s.arthurLen) :
    s.selfDualSign = -(κSign * stdParitySign n) := by
  rw [selfDualSign_eq_of_isMokSummand hs, stdParitySign_of_even hs.2.1 hb]
  ring
/-- Negating both `κSign` and `s.selfDualSign` preserves `IsMokSummand`. -/
theorem isMokSummand_neg_twist_iff (κSign : ℤ) (n : ℕ) (s : MokSummand) :
    IsMokSummand (-κSign) n ⟨s.cuspDim, s.arthurLen, -s.selfDualSign, s.labelId⟩ ↔
      IsMokSummand κSign n s := by
  simp only [IsMokSummand, neg_sq, neg_mul]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ neg_inj

private theorem length_le_totalBlockRank_of_pos {ψ : List MokSummand}
    (hpos : ∀ s ∈ ψ, 1 ≤ blockRank s) : ψ.length ≤ totalBlockRank ψ := by
  induction ψ with
  | nil => simp
  | cons s tail ih =>
    have hs : 1 ≤ blockRank s := hpos s List.mem_cons_self
    have htail := ih (fun t ht ↦ hpos t (List.mem_cons_of_mem s ht))
    rw [List.length_cons, totalBlockRank_cons]
    omega
/-- Any discrete global Mok parameter `ψ` for `U(n)` forces `1 ≤ n` and `ψ.length ≤ n`. -/
theorem rank_bounds_of_isMokDiscrete {κSign : ℤ} {n : ℕ} {ψ : List MokSummand}
    (hψ : IsMokDiscrete κSign n ψ) : 1 ≤ n ∧ ψ.length ≤ n := by
  have hlen : 1 ≤ ψ.length := List.length_pos_iff.mpr hψ.1
  have hle : ψ.length ≤ n := by
    rw [← hψ.2.1]
    exact length_le_totalBlockRank_of_pos (fun s hs ↦ blockRank_pos_of_isMokSummand (hψ.2.2.1 s hs))
  exact ⟨by omega, hle⟩
/-- For a generic Mok parameter, `(ψ.map MokSummand.cuspDim).sum = n`. -/
theorem sum_cuspDim_eq_of_isMokGeneric {κSign : ℤ} {n : ℕ} {ψ : List MokSummand}
    (hψ : IsMokGeneric κSign n ψ) : (ψ.map MokSummand.cuspDim).sum = n := by
  have hmap : ψ.map blockRank = ψ.map MokSummand.cuspDim :=
    List.map_congr_left fun s hs ↦ by rw [blockRank, hψ.2 s hs, mul_one]
  rw [← hmap]
  exact hψ.1.2.1
/-- Every constituent of a generic Mok parameter has `s.selfDualSign = κSign * stdParitySign n`. -/
theorem selfDualSign_uniform_of_isMokGeneric {κSign : ℤ} {n : ℕ} {ψ : List MokSummand}
    (hψ : IsMokGeneric κSign n ψ) {s : MokSummand} (hs : s ∈ ψ) :
    s.selfDualSign = κSign * stdParitySign n := by
  have h1 : Odd s.arthurLen := by
    rw [hψ.2 s hs]
    exact odd_one
  exact selfDualSign_of_odd_arthurLen (hψ.1.2.2.1 s hs) h1
/-- Single-summand constructor for a cuspidal generic parameter `[s]` on `U(n)`. -/
theorem isMokGeneric_singleton {κSign : ℤ} {s : MokSummand}
    (hd : 1 ≤ s.cuspDim) (hb : s.arthurLen = 1) (hκ : κSign ^ 2 = 1)
    (hsign : s.selfDualSign = κSign * stdParitySign s.cuspDim) :
    IsMokGeneric κSign s.cuspDim [s] := by
  refine ⟨⟨List.cons_ne_nil s [], ?_, ?_, List.pairwise_singleton _ s⟩, ?_⟩
  · simp [blockRank, hb]
  · intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    refine ⟨hd, by omega, ?_, ?_⟩
    · rw [hsign, mul_pow, hκ, stdParitySign_sq, one_mul]
    · rw [hb, stdParitySign_one, mul_one, hsign]
  · intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    exact hb
/-- For any positive rank list `dims : List ℕ` (`∀ d ∈ dims, 1 ≤ d`), `dims.length ≤ dims.sum`. -/
theorem length_le_sum_of_one_le {dims : List ℕ} (hpos : ∀ d ∈ dims, 1 ≤ d) :
    dims.length ≤ dims.sum := by
  induction dims with
  | nil => simp
  | cons d tail ih =>
    have hd : 1 ≤ d := hpos d List.mem_cons_self
    have htail := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem d hx))
    simp only [List.length_cons, List.sum_cons]
    omega
/-- **Endoscopic Parity-Twist Defect (via `stdParitySign`)**: for any nonempty list `dims` of
positive unitary ranks, `dims.length ≤ dims.sum` and
`(dims.map stdParitySign).prod = (-1)^(dims.sum - dims.length)`. -/
theorem prod_stdParitySign_eq_pow_defect {dims : List ℕ}
    (hne : dims ≠ []) (hpos : ∀ d ∈ dims, 1 ≤ d) :
    dims.length ≤ dims.sum ∧
      (dims.map stdParitySign).prod = (-1 : ℤ) ^ (dims.sum - dims.length) := by
  refine ⟨length_le_sum_of_one_le hpos, ?_⟩
  induction dims with
  | nil => exact absurd rfl hne
  | cons d tail ih =>
    cases tail with
    | nil => simp [stdParitySign]
    | cons d₂ rest =>
      have hd : 1 ≤ d := hpos d List.mem_cons_self
      have htail_pos : ∀ x ∈ d₂ :: rest, 1 ≤ x :=
        fun x hx ↦ hpos x (List.mem_cons_of_mem d hx)
      have htail_le := length_le_sum_of_one_le htail_pos
      have hrec := ih (List.cons_ne_nil d₂ rest) htail_pos
      rw [List.map_cons, List.prod_cons, hrec, stdParitySign, ← pow_add]
      have hexp : d - 1 + ((d₂ :: rest).sum - (d₂ :: rest).length) =
          (d :: d₂ :: rest).sum - (d :: d₂ :: rest).length := by
        simp only [List.sum_cons, List.length_cons] at htail_le ⊢
        omega
      rw [hexp]
/-- **Endoscopic Parity-Twist Defect Theorem** (Mok 2015, Section 2.4 and Theorem 2.5.1): for any
nonempty positive rank partition `dims` summing to `n`, the product of constituent standard signs
`∏_{k=1}^r (-1)^(n_k - 1)` equals `(-1)^(n - r)`. -/
theorem endoscopic_parity_twist_defect {dims : List ℕ} {n : ℕ}
    (hne : dims ≠ []) (hpos : ∀ d ∈ dims, 1 ≤ d)
    (hsum : dims.sum = n) (hlen : dims.length ≤ n) :
    (dims.map (fun d ↦ (-1 : ℤ) ^ (d - 1))).prod = (-1 : ℤ) ^ (n - dims.length) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlen
  change (dims.map stdParitySign).prod = (-1 : ℤ) ^ (n - dims.length)
  rw [(prod_stdParitySign_eq_pow_defect hne hpos).2, hsum, hk, Nat.add_sub_cancel_left]
/-- **Factorization of the Endoscopic Sign Product**: for any nonempty positive rank list `dims`,
`(dims.map stdParitySign).prod = stdParitySign dims.sum * stdParitySign dims.length`. -/
theorem prod_stdParitySign_eq_mul_length_sign {dims : List ℕ}
    (hne : dims ≠ []) (hpos : ∀ d ∈ dims, 1 ≤ d) :
    (dims.map stdParitySign).prod = stdParitySign dims.sum * stdParitySign dims.length := by
  have hlen1 : 1 ≤ dims.length := List.length_pos_iff.mpr hne
  have hle : dims.length ≤ dims.sum := length_le_sum_of_one_le hpos
  have hexp : dims.sum - 1 = (dims.sum - dims.length) + (dims.length - 1) := by omega
  have hsum_sign : stdParitySign dims.sum =
      (dims.map stdParitySign).prod * stdParitySign dims.length := by
    rw [(prod_stdParitySign_eq_pow_defect hne hpos).2, stdParitySign, stdParitySign, hexp, pow_add]
  calc
    (dims.map stdParitySign).prod
        = (dims.map stdParitySign).prod *
            (stdParitySign dims.length * stdParitySign dims.length) := by
          rw [stdParitySign_mul_self, mul_one]
    _ = ((dims.map stdParitySign).prod * stdParitySign dims.length) *
          stdParitySign dims.length := by ring
    _ = stdParitySign dims.sum * stdParitySign dims.length := by rw [← hsum_sign]
/-- **Untwisted Endoscopic Sign Criterion (`Even (r - 1)`)**: for `1 ≤ dims.length`,
`(dims.map stdParitySign).prod = stdParitySign dims.sum` iff `Even (dims.length - 1)`. -/
theorem untwisted_endoscopic_sign_iff_even_pred {dims : List ℕ}
    (hne : dims ≠ []) (hpos : ∀ d ∈ dims, 1 ≤ d) (hlen : 1 ≤ dims.length) :
    (dims.map stdParitySign).prod = stdParitySign dims.sum ↔ Even (dims.length - 1) := by
  rw [prod_stdParitySign_eq_mul_length_sign hne hpos]
  have hunit : stdParitySign dims.sum ≠ 0 := stdParitySign_ne_zero dims.sum
  have hmul_iff : stdParitySign dims.sum * stdParitySign dims.length = stdParitySign dims.sum ↔
      stdParitySign dims.length = 1 :=
    ⟨fun h ↦ mul_left_cancel₀ hunit (h.trans (mul_one _).symm), fun h ↦ by rw [h, mul_one]⟩
  rw [hmul_iff, stdParitySign_eq_one_iff_odd hlen]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k, by omega⟩⟩
/-- **Untwisted Endoscopic Sign Criterion (`Odd r`)**: the product of constituent standard signs
preserves `stdParitySign dims.sum` if and only if `Odd dims.length`. -/
theorem untwisted_endoscopic_sign_iff_odd_length {dims : List ℕ}
    (hne : dims ≠ []) (hpos : ∀ d ∈ dims, 1 ≤ d) :
    (dims.map stdParitySign).prod = stdParitySign dims.sum ↔ Odd dims.length := by
  have hlen : 1 ≤ dims.length := List.length_pos_iff.mpr hne
  rw [prod_stdParitySign_eq_mul_length_sign hne hpos]
  have hunit : stdParitySign dims.sum ≠ 0 := stdParitySign_ne_zero dims.sum
  rw [← stdParitySign_eq_one_iff_odd hlen]
  exact ⟨fun h ↦ mul_left_cancel₀ hunit (h.trans (mul_one _).symm), fun h ↦ by rw [h, mul_one]⟩
/-- **Even-Factor Endoscopic Sign Flip**: whenever `Even dims.length` (such as `r = 2`),
`(dims.map stdParitySign).prod = twistedParitySign dims.sum`, necessitating Mok's `κ`-shift. -/
theorem even_length_endoscopic_sign_flip {dims : List ℕ}
    (hne : dims ≠ []) (hpos : ∀ d ∈ dims, 1 ≤ d) (heven : Even dims.length) :
    (dims.map stdParitySign).prod = twistedParitySign dims.sum := by
  have hlen : 1 ≤ dims.length := List.length_pos_iff.mpr hne
  rw [prod_stdParitySign_eq_mul_length_sign hne hpos, stdParitySign_of_even hlen heven,
    twistedParitySign]
  ring

/-! ### 4. Centralizer component group `S_ψ ≃ (ℤ / 2ℤ)^(r - 1)` and Arthur-Kottwitz projector -/

private theorem zmod2_val_cases (x : ZMod 2) : x.val = 0 ∨ x.val = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  omega

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases zmod2_val_cases x with h0 | h1
  · exact Or.inl (ZMod.val_injective 2 h0)
  · exact Or.inr (ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm))

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · rfl
  · apply ZMod.val_injective
    rw [ZMod.val_add, ZMod.val_one 2, ZMod.val_zero]

private theorem zmod2_add_eq_one_of_ne {x y : ZMod 2} (hxy : x ≠ y) : x + y = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · rcases zmod2_eq_zero_or_one y with rfl | rfl
    · exact absurd rfl hxy
    · exact zero_add 1
  · rcases zmod2_eq_zero_or_one y with rfl | rfl
    · exact add_zero 1
    · exact absurd rfl hxy
/-- Diagonal centralizer line `ℤ / 2ℤ · (1, …, 1)` inside `(Fin r → ZMod 2)`, representing the
image of `Z(Ĝ)^Γ = {± I_n}` inside `S_ψ^+ ≃ (ℤ / 2ℤ)^r`. -/
def diagCentralizerSub (r : ℕ) : Submodule (ZMod 2) (Fin r → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ ↦ 1}
/-- Membership in `diagCentralizerSub r` via scalar multiple `c • (1, …, 1)`. -/
@[scoped simp] theorem mem_diagCentralizerSub_iff (r : ℕ) (v : Fin r → ZMod 2) :
    v ∈ diagCentralizerSub r ↔ ∃ c : ZMod 2, c • (fun _ : Fin r ↦ (1 : ZMod 2)) = v := by
  rw [diagCentralizerSub, Submodule.mem_span_singleton]
/-- Two-element characterization: `v ∈ diagCentralizerSub r` iff `v = 0` or `v = (1, …, 1)`. -/
theorem mem_diagCentralizerSub_cases (r : ℕ) (v : Fin r → ZMod 2) :
    v ∈ diagCentralizerSub r ↔ v = 0 ∨ v = fun _ ↦ 1 := by
  rw [mem_diagCentralizerSub_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩
/-- Constructive decidable membership in `diagCentralizerSub r`. -/
scoped instance instDecidableMemDiagSub (r : ℕ) : DecidablePred (· ∈ diagCentralizerSub r) :=
  fun v ↦ decidable_of_iff (v = 0 ∨ v = fun _ ↦ 1) (mem_diagCentralizerSub_cases r v).symm
/-- Concrete `𝔽₂`-quotient space `(Fin r → ZMod 2) ⧸ diagCentralizerSub r` modeling Mok's global
component group `𝒮_ψ = S_ψ / Z(Ĝ)^Γ ≃ (ℤ / 2ℤ)^(r - 1)`. -/
def mokComponentQuot (r : ℕ) : Type := (Fin r → ZMod 2) ⧸ diagCentralizerSub r
/-- Additive abelian group structure on `mokComponentQuot r`. -/
scoped instance instAddCommGroupMokQuot (r : ℕ) : AddCommGroup (mokComponentQuot r) :=
  Submodule.Quotient.addCommGroup (diagCentralizerSub r)
/-- `ZMod 2`-vector space structure on `mokComponentQuot r`. -/
scoped instance instModuleMokQuot (r : ℕ) : Module (ZMod 2) (mokComponentQuot r) :=
  Submodule.Quotient.module (diagCentralizerSub r)
/-- Constructive decidable equality on `mokComponentQuot r`. -/
scoped instance instDecidableEqMokQuot (r : ℕ) : DecidableEq (mokComponentQuot r) :=
  @Quotient.decidableEq (Fin r → ZMod 2) (Submodule.quotientRel (diagCentralizerSub r))
    (fun x y ↦ decidable_of_iff (x - y ∈ diagCentralizerSub r)
      (Submodule.quotientRel_def (diagCentralizerSub r)).symm)
/-- Canonical finite type structure on `mokComponentQuot r`. -/
scoped instance instFintypeMokQuot (r : ℕ) : Fintype (mokComponentQuot r) :=
  @Quotient.fintype (Fin r → ZMod 2) inferInstance
    (Submodule.quotientRel (diagCentralizerSub r))
    (fun x y ↦ decidable_of_iff (x - y ∈ diagCentralizerSub r)
      (Submodule.quotientRel_def (diagCentralizerSub r)).symm)
/-- Finite-dimensionality of `mokComponentQuot r` over `ZMod 2`. -/
scoped instance instFinDimMokQuot (r : ℕ) : FiniteDimensional (ZMod 2) (mokComponentQuot r) :=
  Module.Finite.quotient (ZMod 2) (diagCentralizerSub r)
/-- Inhabited instance on `mokComponentQuot r` given by `0`. -/
scoped instance instInhabitedMokQuot (r : ℕ) : Inhabited (mokComponentQuot r) := ⟨0⟩
/-- Canonical `𝔽₂`-linear quotient projection `(Fin r → ZMod 2) →ₗ[ZMod 2] mokComponentQuot r`. -/
def mkMokQuot (r : ℕ) : (Fin r → ZMod 2) →ₗ[ZMod 2] mokComponentQuot r :=
  (diagCentralizerSub r).mkQ
/-- Coordinate `𝔽₂`-linear functional `s ↦ ∑ k, ε_k s_k` on `(Fin r → ZMod 2)`. -/
def signLinearForm (r : ℕ) (ε : Fin r → ZMod 2) : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun s := ∑ k : Fin r, ε k * s k
  map_add' s t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_add]
  map_smul' c s := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Even-sum condition `∑_{k=0}^{r-1} ε_k = 0` in `ZMod 2` characterizing characters descending
to `𝒮_ψ`. -/
def IsEvenSign (r : ℕ) (ε : Fin r → ZMod 2) : Prop := (∑ k : Fin r, ε k) = 0
/-- For `1 ≤ r`, the generator `(1, …, 1) : Fin r → ZMod 2` of `diagCentralizerSub r` is nonzero. -/
theorem diag_one_ne_zero {r : ℕ} (hr : 1 ≤ r) : (fun _ : Fin r ↦ (1 : ZMod 2)) ≠ 0 := by
  intro h0
  exact one_ne_zero (congrFun h0 ⟨0, hr⟩)
/-- For `1 ≤ r`, `diagCentralizerSub r` has `𝔽₂`-dimension `1`. -/
theorem finrank_diagCentralizerSub {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank (ZMod 2) (diagCentralizerSub r) = 1 :=
  finrank_span_singleton (diag_one_ne_zero hr)
/-- For `1 ≤ r`, `diagCentralizerSub r` has cardinality `2`. -/
theorem card_diagCentralizerSub {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (diagCentralizerSub r) = 2 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := diagCentralizerSub r)]
  rw [finrank_diagCentralizerSub hr, ZMod.card 2, pow_one]
/-- **Dimension of Mok's Component Group**: for `1 ≤ r`,
`dim_{𝔽₂}(mokComponentQuot r) = r - 1`. -/
theorem finrank_mokComponentQuot {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank (ZMod 2) (mokComponentQuot r) = r - 1 := by
  change Module.finrank (ZMod 2) ((Fin r → ZMod 2) ⧸ diagCentralizerSub r) = r - 1
  rw [Submodule.finrank_quotient (diagCentralizerSub r)]
  rw [Module.finrank_fin_fun (ZMod 2), finrank_diagCentralizerSub hr]
/-- **Order of Mok's Component Group** (`|𝒮_ψ| = 2^(r - 1)`, Mok 2015, Section 2.2): for `1 ≤ r`,
`Fintype.card (mokComponentQuot r) = 2 ^ (r - 1)`. -/
theorem card_mokComponentQuot {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (mokComponentQuot r) = 2 ^ (r - 1) := by
  have hcard : Fintype.card (mokComponentQuot r) =
      Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (mokComponentQuot r) :=
    Module.card_eq_pow_finrank
  rw [hcard, finrank_mokComponentQuot hr, ZMod.card 2]
/-- **Single-block stability (`r = 1`)**: `Fintype.card (mokComponentQuot 1) = 1`, proving global
`L`-packet stability for irreducible cuspidal parameters. -/
@[scoped simp] theorem card_mokComponentQuot_one : Fintype.card (mokComponentQuot 1) = 1 := by
  rw [card_mokComponentQuot (le_refl 1)]
  norm_num
/-- `mokComponentQuot 1` is a subsingleton. -/
theorem subsingleton_mokComponentQuot_one : Subsingleton (mokComponentQuot 1) :=
  Fintype.card_le_one_iff_subsingleton.mp (le_of_eq card_mokComponentQuot_one)
/-- For `1 ≤ r`, `|𝒮_ψ| = 1` if and only if `r = 1`. -/
theorem card_mokComponentQuot_eq_one_iff {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (mokComponentQuot r) = 1 ↔ r = 1 := by
  rw [card_mokComponentQuot hr]
  refine ⟨fun hpow ↦ ?_, fun hr1 ↦ ?_⟩
  · by_contra hne
    have hge : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · subst hr1
    norm_num
/-- Surjectivity and kernel of `mkMokQuot r`. -/
theorem mkMokQuot_surjective_and_ker (r : ℕ) :
    Function.Surjective (mkMokQuot r) ∧ LinearMap.ker (mkMokQuot r) = diagCentralizerSub r :=
  ⟨Submodule.Quotient.mk_surjective (diagCentralizerSub r),
    Submodule.ker_mkQ (diagCentralizerSub r)⟩
/-- Evaluation of `signLinearForm r ε` on `s : Fin r → ZMod 2`. -/
@[scoped simp] theorem signLinearForm_apply (r : ℕ) (ε s : Fin r → ZMod 2) :
    signLinearForm r ε s = ∑ k : Fin r, ε k * s k := rfl
/-- `signLinearForm r ε` vanishes on `diagCentralizerSub r` if and only if `IsEvenSign r ε`. -/
theorem diagCentralizerSub_le_ker_iff (r : ℕ) (ε : Fin r → ZMod 2) :
    diagCentralizerSub r ≤ LinearMap.ker (signLinearForm r ε) ↔ IsEvenSign r ε := by
  rw [diagCentralizerSub, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
    signLinearForm_apply, IsEvenSign]
  simp
/-- Descended `𝔽₂`-linear sign functional on `mokComponentQuot r`. -/
def evenSignFunctional (r : ℕ) (ε : Fin r → ZMod 2) (hε : IsEvenSign r ε) :
    mokComponentQuot r →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (diagCentralizerSub r) (signLinearForm r ε)
    ((diagCentralizerSub_le_ker_iff r ε).mpr hε)
/-- Evaluation of `evenSignFunctional` on `mkMokQuot r s`. -/
@[scoped simp] theorem evenSignFunctional_mk (r : ℕ) (ε : Fin r → ZMod 2)
    (hε : IsEvenSign r ε) (s : Fin r → ZMod 2) :
    evenSignFunctional r ε hε (mkMokQuot r s) = ∑ k : Fin r, ε k * s k := rfl
/-- Uniqueness of the descended functional on `mokComponentQuot r`. -/
theorem evenSignFunctional_unique (r : ℕ) (ε : Fin r → ZMod 2) (hε : IsEvenSign r ε)
    {φ : mokComponentQuot r →ₗ[ZMod 2] ZMod 2}
    (hφ : ∀ s : Fin r → ZMod 2, φ (mkMokQuot r s) = ∑ k : Fin r, ε k * s k) :
    φ = evenSignFunctional r ε hε := by
  ext q
  obtain ⟨s, rfl⟩ := (mkMokQuot_surjective_and_ker r).1 q
  rw [hφ s, evenSignFunctional_mk]
/-- Arthur's unnormalized global multiplicity pairing sum over `(Fin r → ZMod 2)`:
`∑_{s ∈ (ℤ/2ℤ)^r} (-1)^(⟨ε + η, s⟩)`. -/
def arthurMultiplicitySum (r : ℕ) (ε η : Fin r → ZMod 2) : ℤ :=
  ∑ s : Fin r → ZMod 2, (-1 : ℤ) ^ ((∑ k : Fin r, (ε k + η k) * s k).val)
/-- Component-quotient multiplicity sum over `𝒮_ψ = mokComponentQuot r` in Mok's Theorem 2.5.2. -/
def quotMultiplicitySum (r : ℕ) (ε η : Fin r → ZMod 2)
    (hε : IsEvenSign r ε) (hη : IsEvenSign r η) : ℤ :=
  ∑ q : mokComponentQuot r,
    (-1 : ℤ) ^ ((evenSignFunctional r ε hε q + evenSignFunctional r η hη q).val)
/-- Multiplicativity of the sign character `x ↦ (-1)^(x.val)` on `ZMod 2`. -/
theorem zmod2_sign_pow_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  rw [ZMod.val_add]
  rcases zmod2_val_cases a with ha | ha
  · rcases zmod2_val_cases b with hb | hb
    · rw [ha, hb]
      norm_num
    · rw [ha, hb]
      norm_num
  · rcases zmod2_val_cases b with hb | hb
    · rw [ha, hb]
      norm_num
    · rw [ha, hb]
      norm_num

private theorem zmod2_sign_shift_one_sum_zero (z : ZMod 2) :
    (-1 : ℤ) ^ z.val + (-1 : ℤ) ^ (z + 1).val = 0 := by
  rw [zmod2_sign_pow_add, ZMod.val_one 2]
  ring
/-- Symmetry of `arthurMultiplicitySum r ε η` in `(ε, η)`. -/
theorem arthurMultiplicitySum_comm (r : ℕ) (ε η : Fin r → ZMod 2) :
    arthurMultiplicitySum r ε η = arthurMultiplicitySum r η ε := by
  simp only [arthurMultiplicitySum, add_comm]
/-- **Diagonal Multiplicity Sum (`ε = η`)**: `arthurMultiplicitySum r ε ε = 2 ^ r`. -/
@[scoped simp] theorem arthurMultiplicitySum_self (r : ℕ) (ε : Fin r → ZMod 2) :
    arthurMultiplicitySum r ε ε = 2 ^ r := by
  rw [arthurMultiplicitySum]
  have hzero : ∀ s : Fin r → ZMod 2, (∑ k : Fin r, (ε k + ε k) * s k) = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun k _ ↦ by rw [zmod2_add_self (ε k), zero_mul]
  have hcard : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by simp [ZMod.card 2]
  calc
    (∑ s : Fin r → ZMod 2, (-1 : ℤ) ^ ((∑ k : Fin r, (ε k + ε k) * s k).val))
        = ∑ _s : Fin r → ZMod 2, (1 : ℤ) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hzero s, ZMod.val_zero, pow_zero]
    _ = (Fintype.card (Fin r → ZMod 2) : ℤ) := by simp
    _ = 2 ^ r := by
      rw [hcard]
      push_cast
      rfl
/-- **Character Orthogonality (`ε ≠ η`)**: when `ε ≠ η` on `Fin r → ZMod 2`, pairing each `s`
with `Function.update s k₀ (s k₀ + 1)` at a coordinate `k₀` where `ε k₀ ≠ η k₀` cancels every
pair in `arthurMultiplicitySum r ε η`, yielding `0`. -/
theorem arthurMultiplicitySum_eq_zero_of_ne (r : ℕ) {ε η : Fin r → ZMod 2} (hne : ε ≠ η) :
    arthurMultiplicitySum r ε η = 0 := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  have hdiff : ε k₀ + η k₀ = 1 := zmod2_add_eq_one_of_ne hk₀
  rw [arthurMultiplicitySum]
  refine Finset.sum_involution (fun s _ ↦ Function.update s k₀ (s k₀ + 1)) ?_ ?_ ?_ ?_
  · intro s _
    have hshift : (∑ k : Fin r, (ε k + η k) * Function.update s k₀ (s k₀ + 1) k) =
        (∑ k : Fin r, (ε k + η k) * s k) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      have herase : ∑ k ∈ Finset.univ.erase k₀,
          (ε k + η k) * Function.update s k₀ (s k₀ + 1) k =
          ∑ k ∈ Finset.univ.erase k₀, (ε k + η k) * s k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase, Function.update_self, hdiff, one_mul, one_mul]
      ring
    rw [hshift]
    exact zmod2_sign_shift_one_sum_zero _
  · intro s _ _ hfix
    have hcoord : Function.update s k₀ (s k₀ + 1) k₀ = s k₀ := congrFun hfix k₀
    rw [Function.update_self] at hcoord
    have h10 : (1 : ZMod 2) = 0 := by
      calc
        (1 : ZMod 2) = (s k₀ + 1) - s k₀ := by ring
        _ = s k₀ - s k₀ := by rw [hcoord]
        _ = 0 := by ring
    exact one_ne_zero h10
  · intro s _
    exact Finset.mem_univ _
  · intro s _
    ext k
    by_cases hk : k = k₀
    · subst hk
      rw [Function.update_self, Function.update_self, add_assoc, zmod2_add_self 1, add_zero]
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
/-- Complete Kronecker-orthogonality formula for `arthurMultiplicitySum r ε η`. -/
theorem arthurMultiplicitySum_eq_ite (r : ℕ) (ε η : Fin r → ZMod 2) :
    arthurMultiplicitySum r ε η = if ε = η then 2 ^ r else 0 := by
  split_ifs with h
  · subst h
    exact arthurMultiplicitySum_self r ε
  · exact arthurMultiplicitySum_eq_zero_of_ne r h
/-- **Descent of Arthur's Multiplicity Sum to `𝒮_ψ = mokComponentQuot r`**: for `1 ≤ r`,
`2 * quotMultiplicitySum r ε η hε hη = arthurMultiplicitySum r ε η`. -/
theorem two_mul_quotMultiplicitySum {r : ℕ} (hr : 1 ≤ r) (ε η : Fin r → ZMod 2)
    (hε : IsEvenSign r ε) (hη : IsEvenSign r η) :
    2 * quotMultiplicitySum r ε η hε hη = arthurMultiplicitySum r ε η := by
  let f : mokComponentQuot r → ℤ := fun q ↦
    (-1 : ℤ) ^ ((evenSignFunctional r ε hε q + evenSignFunctional r η hη q).val)
  have hterm : ∀ s : Fin r → ZMod 2,
      (-1 : ℤ) ^ ((∑ k : Fin r, (ε k + η k) * s k).val) = f (mkMokQuot r s) := by
    intro s
    have hsum_eq : (∑ k : Fin r, (ε k + η k) * s k) =
        evenSignFunctional r ε hε (mkMokQuot r s) +
          evenSignFunctional r η hη (mkMokQuot r s) := by
      rw [evenSignFunctional_mk, evenSignFunctional_mk, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [f, hsum_eq]
  have hfiber_card : ∀ q : mokComponentQuot r,
      (Finset.univ.filter (fun s : Fin r → ZMod 2 ↦ mkMokQuot r s = q)).card = 2 := by
    intro q
    obtain ⟨s₀, rfl⟩ := (mkMokQuot_surjective_and_ker r).1 q
    let oneVec : Fin r → ZMod 2 := fun _ ↦ 1
    have hone_ne : oneVec ≠ 0 := diag_one_ne_zero hr
    have hs_ne : s₀ ≠ s₀ + oneVec := by
      intro heq
      have h0 : oneVec = 0 := by
        calc
          oneVec = (s₀ + oneVec) - s₀ := by ring
          _ = s₀ - s₀ := by rw [← heq]
          _ = 0 := by ring
      exact hone_ne h0
    have hset : Finset.univ.filter (fun s : Fin r → ZMod 2 ↦ mkMokQuot r s = mkMokQuot r s₀) =
        {s₀, s₀ + oneVec} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hmk
        have hsub : s - s₀ ∈ LinearMap.ker (mkMokQuot r) := by
          rw [LinearMap.mem_ker, map_sub, hmk, sub_self]
        rw [(mkMokQuot_surjective_and_ker r).2, mem_diagCentralizerSub_cases] at hsub
        rcases hsub with h0 | h1
        · exact Or.inl (sub_eq_zero.mp h0)
        · exact Or.inr (eq_add_of_sub_eq' h1)
      · rintro (rfl | rfl)
        · rfl
        · rw [map_add]
          have hmem : oneVec ∈ LinearMap.ker (mkMokQuot r) := by
            rw [(mkMokQuot_surjective_and_ker r).2, mem_diagCentralizerSub_cases]
            exact Or.inr rfl
          rw [LinearMap.mem_ker.mp hmem, add_zero]
    rw [hset, Finset.card_pair hs_ne]
  calc
    2 * quotMultiplicitySum r ε η hε hη
        = ∑ q : mokComponentQuot r, (2 : ℤ) * f q := by
          rw [quotMultiplicitySum, Finset.mul_sum]
    _ = ∑ q : mokComponentQuot r,
          ∑ _s ∈ Finset.univ.filter (fun s : Fin r → ZMod 2 ↦ mkMokQuot r s = q), f q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_const, hfiber_card q]
          ring
    _ = ∑ q : mokComponentQuot r,
          ∑ s ∈ Finset.univ.filter (fun s : Fin r → ZMod 2 ↦ mkMokQuot r s = q),
            f (mkMokQuot r s) := by
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
          rw [(Finset.mem_filter.mp hs).2]
    _ = ∑ s : Fin r → ZMod 2, f (mkMokQuot r s) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    _ = arthurMultiplicitySum r ε η := by
          rw [arthurMultiplicitySum]
          exact Finset.sum_congr rfl fun s _ ↦ (hterm s).symm
/-- **Mok Theorem 2.5.2 Multiplicity Formula (`ε = η`)**: for `1 ≤ r`,
`quotMultiplicitySum r ε ε hε hε = 2^(r - 1)`. -/
theorem quotMultiplicitySum_self {r : ℕ} (hr : 1 ≤ r) (ε : Fin r → ZMod 2)
    (hε : IsEvenSign r ε) : quotMultiplicitySum r ε ε hε hε = 2 ^ (r - 1) := by
  have h2 : 2 * quotMultiplicitySum r ε ε hε hε = 2 * 2 ^ (r - 1) := by
    rw [two_mul_quotMultiplicitySum hr ε ε hε hε, arthurMultiplicitySum_self]
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq, pow_succ]
    ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
/-- **Mok Theorem 2.5.2 Vanishing Multiplicity (`ε ≠ η`)**: for `1 ≤ r` and `ε ≠ η`,
`quotMultiplicitySum r ε η hε hη = 0`. -/
theorem quotMultiplicitySum_eq_zero_of_ne {r : ℕ} (hr : 1 ≤ r)
    {ε η : Fin r → ZMod 2} (hε : IsEvenSign r ε) (hη : IsEvenSign r η) (hne : ε ≠ η) :
    quotMultiplicitySum r ε η hε hη = 0 := by
  have h2 : 2 * quotMultiplicitySum r ε η hε hη = 2 * 0 := by
    rw [mul_zero, two_mul_quotMultiplicitySum hr ε η hε hη,
      arthurMultiplicitySum_eq_zero_of_ne r hne]
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2

/-! ### 5. Multi-place ground realizations (`n = 2, 3, 4` over `ℚ` & `ZMod 13`) and sharpness -/

/-- Non-constant rank-`2` split-place rational Satake parameter `(2, 3)` in `(ℚˣ)²`. -/
def ratSplitSatake2 : Fin 2 → ℚˣ :=
  ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
/-- Non-constant rank-`3` conjugate self-dual rational Satake parameter `(2, -1, 1/2)`. -/
def ratSelfDual3 : Fin 3 → ℚˣ :=
  ![Units.mk0 2 (by norm_num), Units.mk0 (-1) (by norm_num), Units.mk0 (1 / 2) (by norm_num)]
/-- Non-constant rank-`4` conjugate self-dual rational Satake parameter `(2, 3, 1/3, 1/2)` in
`(ℚˣ)⁴`. -/
def ratSelfDual4 : Fin 4 → ℚˣ :=
  ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num),
    Units.mk0 (1 / 3) (by norm_num), Units.mk0 (1 / 2) (by norm_num)]
/-- Non-constant rank-`2` split-place Satake parameter `(2, 3)` over `ZMod 13`. -/
def mod13SplitSatake2 : Fin 2 → (ZMod 13)ˣ :=
  ![⟨2, 7, by
      calc
        (2 : ZMod 13) * 7 = ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by rw [ZMod.natCast_self, zero_add], by
      calc
        (7 : ZMod 13) * 2 = ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by rw [ZMod.natCast_self, zero_add]⟩,
    ⟨3, 9, by
      calc
        (3 : ZMod 13) * 9 = 2 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num, by
      calc
        (9 : ZMod 13) * 3 = 2 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num⟩]
/-- Non-constant rank-`3` self-dual Satake parameter `(2, 12, 7)` over `ZMod 13` (`2⁻¹ ≡ 7` and
`12 ≡ -1`). -/
def mod13SelfDual3 : Fin 3 → (ZMod 13)ˣ :=
  ![mod13SplitSatake2 0,
    ⟨12, 12, by
      calc
        (12 : ZMod 13) * 12 = 11 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num, by
      calc
        (12 : ZMod 13) * 12 = 11 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num⟩,
    (mod13SplitSatake2 0)⁻¹]
/-- Non-constant rank-`4` self-dual Satake parameter `(2, 5, 8, 7)` over `ZMod 13` (`2⁻¹ ≡ 7`,
`5⁻¹ ≡ 8`). -/
def mod13SelfDual4 : Fin 4 → (ZMod 13)ˣ :=
  ![mod13SplitSatake2 0,
    ⟨5, 8, by
      calc
        (5 : ZMod 13) * 8 = 3 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num, by
      calc
        (8 : ZMod 13) * 5 = 3 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num⟩,
    ⟨8, 5, by
      calc
        (8 : ZMod 13) * 5 = 3 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num, by
      calc
        (5 : ZMod 13) * 8 = 3 * ((13 : ℕ) : ZMod 13) + 1 := by norm_num
        _ = 1 := by
          rw [ZMod.natCast_self]
          norm_num⟩,
    (mod13SplitSatake2 0)⁻¹]
/-- Ground cuspidal rank-`2` Mok summand `⟨2, 1, 1, 10⟩` for `κ`-twisted `U(2)`. -/
def mokSummandTwist2 : MokSummand := ⟨2, 1, 1, 10⟩
/-- Ground cuspidal rank-`3` Mok summand `⟨3, 1, 1, 20⟩` for standard `U(3)`. -/
def mokSummandStd3 : MokSummand := ⟨3, 1, 1, 20⟩
/-- First endoscopic summand `⟨2, 1, 1, 31⟩` (`κ`-shifted `U(2)` block) in a `2`-block parameter
for standard `U(3)`. -/
def mokSummandSub2 : MokSummand := ⟨2, 1, 1, 31⟩
/-- Second endoscopic summand `⟨1, 1, 1, 32⟩` (`U(1)` character block) in a `2`-block parameter
for standard `U(3)`. -/
def mokSummandSub1 : MokSummand := ⟨1, 1, 1, 32⟩
/-- Non-generic rank-`4` Speh summand `⟨2, 2, 1, 40⟩` (`d_1 = 2, b_1 = 2, σ_1 = +1`) for standard
`U(4)`. -/
def mokSummandSpeh4 : MokSummand := ⟨2, 2, 1, 40⟩
/-- Canonical `Inhabited` instance on `MokSummand` witnessed by `mokSummandStd3`. -/
scoped instance instInhabitedMokSummand : Inhabited MokSummand := ⟨mokSummandStd3⟩
/-- First non-trivial even-sum component character `(1, 1, 0)` on `Fin 3 → ZMod 2`. -/
def signChar3A : Fin 3 → ZMod 2 := ![1, 1, 0]
/-- Second non-trivial even-sum component character `(1, 0, 1)` on `Fin 3 → ZMod 2`. -/
def signChar3B : Fin 3 → ZMod 2 := ![1, 0, 1]
/-- Ground evaluation of contragredient coordinates, Frobenius trace, and Euler polynomial value
for `ratSplitSatake2` on `GL_2(ℚ)`. -/
theorem ratSplitSatake2_invariants :
    (dualSatake 2 ratSplitSatake2 0 : ℚ) = 1 / 3 ∧
      (dualSatake 2 ratSplitSatake2 1 : ℚ) = 1 / 2 ∧
      Matrix.trace (frobDiagGL 2 ratSplitSatake2).val = 5 ∧
      (satakePoly 2 ratSplitSatake2).eval 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dualSatake, ratSplitSatake2]
  · simp [dualSatake, ratSplitSatake2]
  · rw [trace_frobDiagGL, Fin.sum_univ_two]
    simp [ratSplitSatake2]
    norm_num
  · rw [eval_satakePoly, Fin.prod_univ_two]
    simp [ratSplitSatake2]
    norm_num
/-- `ratSelfDual3` is a non-constant self-dual Satake parameter on `GL_3(ℚ)` with trace `3/2`,
determinant `-1`, and anti-diagonal determinant `det(J_3) = -1`. -/
theorem ratSelfDual3_fixed_and_traces :
    IsDualFixed 3 ratSelfDual3 ∧
      Matrix.trace (frobDiagGL 3 ratSelfDual3).val = 3 / 2 ∧
      Matrix.det (frobDiagGL 3 ratSelfDual3).val = -1 ∧
      Matrix.det (antiDiagJ 3 ℚ) = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [dualSatake, ratSelfDual3]
    · simp [dualSatake, ratSelfDual3]
    · simp [dualSatake, ratSelfDual3]
  · rw [trace_frobDiagGL, Fin.sum_univ_three]
    simp [ratSelfDual3]
    norm_num
  · rw [det_frobDiagGL, Fin.prod_univ_three]
    simp [ratSelfDual3]
  · rw [det_antiDiagJ, show Nat.choose 3 2 = 3 by rfl]
    norm_num
/-- `ratSelfDual4` is a non-constant self-dual Satake parameter on `GL_4(ℚ)` with trace `35/6`,
determinant `1`, and anti-diagonal determinant `det(J_4) = 1`. -/
theorem ratSelfDual4_fixed_and_traces :
    IsDualFixed 4 ratSelfDual4 ∧
      Matrix.trace (frobDiagGL 4 ratSelfDual4).val = 35 / 6 ∧
      Matrix.det (frobDiagGL 4 ratSelfDual4).val = 1 ∧
      Matrix.det (antiDiagJ 4 ℚ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [dualSatake, ratSelfDual4]
    · simp [dualSatake, ratSelfDual4]
    · simp [dualSatake, ratSelfDual4]
    · simp [dualSatake, ratSelfDual4]
  · rw [trace_frobDiagGL, Fin.sum_univ_four]
    simp [ratSelfDual4]
    norm_num
  · rw [det_frobDiagGL, Fin.prod_univ_four]
    simp [ratSelfDual4]
  · rw [det_antiDiagJ, show Nat.choose 4 2 = 6 by rfl]
    norm_num
/-- Modular ground realization over `ZMod 13` for `mod13SplitSatake2`, `mod13SelfDual3`, and
`mod13SelfDual4` verifying contragredient reversal and self-duality in ranks `2, 3, 4`. -/
theorem mod13_satake_realizations :
    (dualSatake 2 mod13SplitSatake2 0 : ZMod 13) = 9 ∧
      Matrix.trace (frobDiagGL 2 mod13SplitSatake2).val = 5 ∧
      IsDualFixed 3 mod13SelfDual3 ∧
      IsDualFixed 4 mod13SelfDual4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · rw [trace_frobDiagGL, Fin.sum_univ_two]
    change (2 : ZMod 13) + 3 = 5
    norm_num
  · ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
  · ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
/-- Ground summand compatibility: `mokSummandTwist2`, `mokSummandStd3`, `mokSummandSub2`, and
`mokSummandSpeh4` positively inhabit `IsMokSummand` across ranks `2, 3, 4`. -/
theorem ground_mok_summands :
    IsMokSummand (-1) 2 mokSummandTwist2 ∧
      IsMokSummand 1 3 mokSummandStd3 ∧
      IsMokSummand 1 3 mokSummandSub2 ∧
      IsMokSummand 1 4 mokSummandSpeh4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [IsMokSummand, mokSummandTwist2]
  · simp [IsMokSummand, mokSummandStd3]
  · simp [IsMokSummand, mokSummandSub2]
  · simp [IsMokSummand, mokSummandSpeh4]
/-- Ground verification of Mok discrete and generic parameter predicates across `mokSummandTwist2`
(`κ`-twisted `U(2)`), `mokSummandStd3` (cuspidal `U(3)`), `[mokSummandSub2, mokSummandSub1]`
(`2`-block endoscopic `U(3)`), and `[mokSummandSpeh4]` (Speh `U(4)`). -/
theorem ground_mok_parameters :
    IsMokGeneric (-1) 2 [mokSummandTwist2] ∧
      IsMokGeneric 1 3 [mokSummandStd3] ∧
      IsMokGeneric 1 3 [mokSummandSub2, mokSummandSub1] ∧
      IsMokDiscrete 1 4 [mokSummandSpeh4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isMokGeneric_singleton (by simp [mokSummandTwist2]) rfl (by norm_num)
      (by simp [mokSummandTwist2])
  · exact isMokGeneric_singleton (by simp [mokSummandStd3]) rfl (by norm_num)
      (by simp [mokSummandStd3])
  · refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩, ?_⟩
    · simp [totalBlockRank, blockRank, mokSummandSub2, mokSummandSub1]
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp [IsMokSummand, mokSummandSub2]
      · simp [IsMokSummand, mokSummandSub1]
    · simp [mokSummandSub2, mokSummandSub1]
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rfl
      · rfl
  · refine ⟨List.cons_ne_nil _ _, ?_, ?_, List.pairwise_singleton _ _⟩
    · simp [totalBlockRank, blockRank, mokSummandSpeh4]
    · intro s hs
      rw [List.mem_singleton] at hs
      subst hs
      simp [IsMokSummand, mokSummandSpeh4]
/-- Both `signChar3A = ![1, 1, 0]` and `signChar3B = ![1, 0, 1]` satisfy `IsEvenSign 3` and define
distinct functionals on `mokComponentQuot 3` (`|𝒮_ψ| = 4`) with diagonal multiplicity sum `4` and
cross-character orthogonality `0`. -/
theorem ground_signChar3_orthogonality :
    ∃ (hA : IsEvenSign 3 signChar3A) (hB : IsEvenSign 3 signChar3B),
      Fintype.card (mokComponentQuot 3) = 4 ∧
        quotMultiplicitySum 3 signChar3A signChar3A hA hA = 4 ∧
        quotMultiplicitySum 3 signChar3A signChar3B hA hB = 0 := by
  have hA : IsEvenSign 3 signChar3A := by
    rw [IsEvenSign, Fin.sum_univ_three]
    change (1 : ZMod 2) + 1 + 0 = 0
    rw [zmod2_add_self, zero_add]
  have hB : IsEvenSign 3 signChar3B := by
    rw [IsEvenSign, Fin.sum_univ_three]
    change (1 : ZMod 2) + 0 + 1 = 0
    rw [add_zero, zmod2_add_self]
  have hne : signChar3A ≠ signChar3B := fun heq ↦ one_ne_zero (congrFun heq 1)
  refine ⟨hA, hB, ?_, ?_, ?_⟩
  · rw [card_mokComponentQuot (by omega)]
    norm_num
  · rw [quotMultiplicitySum_self (by omega) signChar3A hA]
    norm_num
  · exact quotMultiplicitySum_eq_zero_of_ne (by omega) hA hB hne
/-- **Sharpness 1 (Even-rank untwisted obstruction)**: at even rank `n = 2`,
`stdParitySign 2 = -1 ≠ 1`, so `mokSummandTwist2 = ⟨2, 1, 1, 10⟩` fails `IsMokSummand 1 2` while
satisfying `κ`-twisted compatibility `IsMokSummand (-1) 2`. -/
theorem sharpness_even_rank_untwisted_sign :
    stdParitySign 2 = -1 ∧
      stdParitySign 2 ≠ 1 ∧
      ¬ IsMokSummand 1 2 mokSummandTwist2 ∧
      IsMokSummand (-1) 2 mokSummandTwist2 := by
  refine ⟨rfl, by norm_num, ?_, ?_⟩
  · intro hbad
    have hsign := hbad.2.2.2
    simp [mokSummandTwist2] at hsign
  · simp [IsMokSummand, mokSummandTwist2]
/-- **Sharpness 2 (Binary endoscopic `U(2) × U(1) → U(3)` and `U(1) × U(1) → U(2)` sign flip)**:
for `r = 2` factors, `([2, 1].map stdParitySign).prod = -1 ≠ 1 = stdParitySign 3` and
`([1, 1].map stdParitySign).prod = 1 ≠ -1 = stdParitySign 2`, so an unshifted `U(2)` summand
`⟨2, 1, stdParitySign 2, 0⟩` cannot embed untwisted into `U(3)`. -/
theorem sharpness_binary_endoscopic_u2_u1_sign :
    ([2, 1].map stdParitySign).prod = -1 ∧
      ([2, 1].map stdParitySign).prod ≠ stdParitySign 3 ∧
      ([1, 1].map stdParitySign).prod ≠ stdParitySign 2 ∧
      ¬ IsMokSummand 1 3 ⟨2, 1, stdParitySign 2, 0⟩ := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro hbad
  have hsign := hbad.2.2.2
  simp at hsign
/-- **Sharpness 3 (Arthur sign multiplicity obstruction)**: on `Fin 2 → ZMod 2`, distinct sign
characters `![1, 0]` and `![0, 1]` satisfy `arthurMultiplicitySum 2 ![1, 0] ![0, 1] = 0 ≠ 4`, so
a non-matching Arthur sign character `ε_ψ ≠ η_π` forces discrete multiplicity `0`. -/
theorem sharpness_arthur_sign_obstruction :
    (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ≠ ![0, 1] ∧
      arthurMultiplicitySum 2 ![(1 : ZMod 2), 0] ![0, 1] = 0 ∧
      arthurMultiplicitySum 2 ![(1 : ZMod 2), 0] ![1, 0] = 4 := by
  have hne : (![(1 : ZMod 2), 0] : Fin 2 → ZMod 2) ≠ ![0, 1] :=
    fun heq ↦ one_ne_zero (congrFun heq 0)
  refine ⟨hne, arthurMultiplicitySum_eq_zero_of_ne 2 hne, ?_⟩
  rw [arthurMultiplicitySum_self]
  norm_num
/-- **Sharpness 4 (Speh `b_k = 2` vs generic `b_k = 1` sign inversion at `n = 4`)**: the Speh
parameter `[mokSummandSpeh4]` (`b_1 = 2, σ_1 = +1`) satisfies `IsMokDiscrete 1 4`, yet fails
`IsMokGeneric 1 4`, and replacing `arthurLen = 2` with `1` (`⟨4, 1, 1, 40⟩`) violates
`IsMokSummand 1 4`. -/
theorem sharpness_speh_vs_generic_sign :
    IsMokDiscrete 1 4 [mokSummandSpeh4] ∧
      ¬ IsMokGeneric 1 4 [mokSummandSpeh4] ∧
      ¬ IsMokSummand 1 4 ⟨4, 1, 1, 40⟩ := by
  refine ⟨ground_mok_parameters.2.2.2, ?_, ?_⟩
  · intro hgen
    have hb := hgen.2 mokSummandSpeh4 (List.mem_singleton.mpr rfl)
    simp [mokSummandSpeh4] at hb
  · intro hbad
    have hsign := hbad.2.2.2
    simp at hsign

end NumberTheory.Automorphic.MokEndoscopClass
