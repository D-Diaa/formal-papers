module

public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Tactic

/-!
# Local-Global Compatibility and Exact Weil-Deligne Matching Away from `ℓ`

This module formalizes the algebraic core of Ana Caraiani's local-global compatibility theorem
at finite places `w ∤ ℓ` (*Duke Math. J.* 161, 2012, Theorem 1.1), strengthening the
Frobenius-semisimplified local-global theorems of Michael Harris and Richard Taylor (*Ann. of
Math. Stud.* 151, 2001) and Sug Woo Shin (*Ann. of Math.* (2) 173, 2011, Theorem 1.2) via
Pierre Deligne's Weil-Deligne formalism (*Lecture Notes in Math.* 349, 1973):

1. **Half-integral local Langlands determinant shift `(1 - n) / 2`**:
   over any characteristic-zero coefficient field `K`, the unitary-to-algebraic determinant
   normalization exponent `langlandsHalfShift K n` equals `(1 - n) / 2`, vanishes at `n = 1`,
   steps by `-1 / 2` under `n ↦ n + 1`, satisfies conjugate-self-dual shift anti-symmetry
   `langlandsHalfShift K n + (n - 1) = -langlandsHalfShift K n`, is injective in `n`, and
   evaluates over `ℚ` to `-1 / 2`, `-1`, and `-3 / 2` at ranks `2, 3, 4`.
2. **Concrete matrix Weil-Deligne parameters and automatic monodromy trace vanishing**:
   for a number field `E` and characteristic-zero field `K`, `WeilDeligneParam E K n` packages
   the rational prime `ℓ`, place norm `q_w`, invertible Frobenius operator `Φ ∈ GL_n(K)`, and
   monodromy matrix `N ∈ M_n(K)`. Under the away-from-`ℓ` Weil-Deligne condition
   `IsWeilDelignePair` (`1 ≤ n`, `Nat.Prime ℓ`, `2 ≤ q_w`, `Nat.Coprime ℓ q_w`, and
   `Φ N = q_w • (N Φ)`), iterated commutation `Φ N^k = q_w^k • (N^k Φ)` forces
   `Matrix.trace (N^k) = 0` for every `1 ≤ k` and `N.det = 0`, yielding unconditional
   nilpotency `N^2 = 0` in rank `2`.
3. **Full Weil-Deligne intertwining isomorphism, contragredient duality, and scalar twists**:
   simultaneous `GL_n(K)`-conjugation `IntertwinesWeilDeligne` / `AreWeilDeligneIso` forms an
   equivalence relation preserving `IsWeilDelignePair`, all Frobenius power traces and
   determinants, AND every monodromy power vanishing/nonvanishing condition `N^k = 0`, together
   with involutive contragredient duality `dualWeilDeligne` and unramified scalar Frobenius
   twists `scalarTwistWD` and contragredient admissibility `isWeilDelignePair_dualWeilDeligne`.
4. **Caraiani full compatibility transfer theorem**:
   when the Galois Weil-Deligne parameter `galoisWD` and shifted local Langlands parameter
   `automorphicWD` are `AreWeilDeligneIso`-isomorphic, validity, unramified monodromy vanishing
   (`N = 0`), regular unipotence (`N^(n - 1) ≠ 0` for `2 ≤ n`), nilpotency bounds, and all
   Frobenius power traces transfer identically between the automorphic and Galois sides.
5. **Closed ground realizations and monodromy separation**:
   concrete `ℚ`-rational Steinberg (`n = 2`, `N ≠ 0`, `N^2 = 0`), scaled-Steinberg (`P ≠ 1`
   intertwining), unramified principal-series (`n = 2`, `N = 0` with identical Frobenius
   operator to Steinberg, separating Caraiani's full isomorphism from Frobenius-only trace
   matching), regular unipotent (`n = 3`, `N^2 ≠ 0`, `N^3 = 0`), and `w ∣ ℓ` non-coprime
   obstruction (`ℓ = q_w = 2`) realizations.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.WeilDeligneMatch

/-! ### 1. Half-Integral Local Langlands Determinant Shift `(1 - n) / 2` -/

/-- Half-integral local Langlands determinant normalization exponent `(1 - n) / 2` over a
characteristic-zero coefficient field `K`, matching unitary local representations `Π_w` of
`GL_n(E_w)` to algebraic `ℓ`-adic Galois representations via `Π_w ⊗ |det|_w^((1 - n) / 2)`. -/
noncomputable def langlandsHalfShift (K : Type*) [Field K] [CharZero K] (n : ℕ) : K :=
  (invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)).invOf * (1 - (n : K))

/-- The local Langlands half-shift equals `(1 - n) / 2` in any characteristic-zero field `K`. -/
theorem langlandsHalfShift_eq_div (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    langlandsHalfShift K n = (1 - (n : K)) / 2 := by
  unfold langlandsHalfShift
  rw [invOf_eq_inv, div_eq_inv_mul]

/-- Doubling `langlandsHalfShift K n` recovers the integer-cast shift `1 - n` in `K`. -/
theorem two_mul_langlandsHalfShift (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    2 * langlandsHalfShift K n = 1 - (n : K) := by
  rw [langlandsHalfShift_eq_div]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  field_simp [htwo]

/-- Adding `langlandsHalfShift K n` to itself recovers `1 - n` in `K`. -/
theorem langlandsHalfShift_add_self (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    langlandsHalfShift K n + langlandsHalfShift K n = 1 - (n : K) := by
  have h := two_mul_langlandsHalfShift K n
  linear_combination h

/-- At degenerate rank `n = 0`, the half-integral shift evaluates to `1 / 2`. -/
@[scoped simp]
theorem langlandsHalfShift_zero (K : Type*) [Field K] [CharZero K] :
    langlandsHalfShift K 0 = 1 / 2 := by
  rw [langlandsHalfShift_eq_div, Nat.cast_zero, sub_zero]

/-- At rank `n = 1` (`GL_1` class field theory), the local Langlands half-shift vanishes. -/
@[scoped simp]
theorem langlandsHalfShift_one (K : Type*) [Field K] [CharZero K] :
    langlandsHalfShift K 1 = 0 := by
  rw [langlandsHalfShift_eq_div, Nat.cast_one, sub_self, zero_div]

/-- Incrementing the rank from `n` to `n + 1` shifts `langlandsHalfShift` by `-1 / 2`. -/
theorem langlandsHalfShift_succ (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    langlandsHalfShift K (n + 1) = langlandsHalfShift K n - 1 / 2 := by
  rw [langlandsHalfShift_eq_div, langlandsHalfShift_eq_div, Nat.cast_add, Nat.cast_one]
  ring

/-- Incrementing the rank by `2` shifts `langlandsHalfShift` by `-1` (one full Tate twist). -/
theorem langlandsHalfShift_add_two (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    langlandsHalfShift K (n + 2) = langlandsHalfShift K n - 1 := by
  rw [langlandsHalfShift_eq_div, langlandsHalfShift_eq_div, Nat.cast_add, Nat.cast_ofNat]
  ring

/-- Polarized conjugate-self-dual shift identity: combining `langlandsHalfShift K n` with the
essential duality twist `n - 1` negates the half-shift. -/
theorem langlandsHalfShift_dual_sum (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    langlandsHalfShift K n + ((n : K) - 1) = -langlandsHalfShift K n := by
  have h := two_mul_langlandsHalfShift K n
  linear_combination h

/-- Symmetric cancellation between `(n - 1) / 2` and `langlandsHalfShift K n`. -/
theorem langlandsHalfShift_sub_dual (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((n : K) - 1) / 2 + langlandsHalfShift K n = 0 := by
  rw [langlandsHalfShift_eq_div]
  ring

/-- Exact rational evaluation at rank `n = 2` (`GL_2` modular/automorphic forms): `-1 / 2`. -/
theorem langlandsHalfShift_rat_two : langlandsHalfShift ℚ 2 = -1 / 2 := by
  rw [langlandsHalfShift_eq_div]
  norm_num

/-- Exact rational evaluation at rank `n = 3` (`GL_3` integral shift): `-1`. -/
theorem langlandsHalfShift_rat_three : langlandsHalfShift ℚ 3 = -1 := by
  rw [langlandsHalfShift_eq_div]
  norm_num

/-- Exact rational evaluation at rank `n = 4` (`GL_4` half-integral shift): `-3 / 2`. -/
theorem langlandsHalfShift_rat_four : langlandsHalfShift ℚ 4 = -3 / 2 := by
  rw [langlandsHalfShift_eq_div]
  norm_num

/-- Over any characteristic-zero field `K`, `langlandsHalfShift K` uniquely determines `n`. -/
theorem langlandsHalfShift_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (langlandsHalfShift K) := by
  intro n₁ n₂ hEq
  have h1 := two_mul_langlandsHalfShift K n₁
  have h2 := two_mul_langlandsHalfShift K n₂
  rw [hEq] at h1
  exact Nat.cast_injective (sub_right_inj.mp (h1.symm.trans h2))

/-! ### 2. Concrete Matrix Weil-Deligne Parameters and Automatic Monodromy Nilpotency -/

/-- Concrete `n`-dimensional matrix Weil-Deligne parameter over a number field `E` and a
characteristic-zero coefficient field `K`, recording the rational prime `ℓ`, the finite-place
residue norm `q_w`, the invertible Frobenius operator `Φ ∈ GL_n(K)`, and the monodromy matrix
`N ∈ M_n(K)`. -/
structure WeilDeligneParam (E : Type*) [Field E] [NumberField E]
    (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  /-- Rational prime `ℓ` of the `ℓ`-adic Galois representation. -/
  primeEll : ℕ
  /-- Cardinality `q_w = #k(w)` of the residue field at the finite place `w` of `E`. -/
  residueNorm : ℕ
  /-- Invertible Frobenius action matrix `Φ ∈ GL_n(K)`. -/
  frobOp : Matrix.GeneralLinearGroup (Fin n) K
  /-- Monodromy endomorphism matrix `N ∈ M_n(K)`. -/
  monodromyOp : Matrix (Fin n) (Fin n) K

/-- Extensionality for concrete matrix Weil-Deligne parameters `WeilDeligneParam`. -/
@[scoped ext]
theorem weilDeligneParam_ext {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W₁ W₂ : WeilDeligneParam E K n}
    (hEll : W₁.primeEll = W₂.primeEll) (hNorm : W₁.residueNorm = W₂.residueNorm)
    (hFrob : W₁.frobOp = W₂.frobOp) (hMono : W₁.monodromyOp = W₂.monodromyOp) :
    W₁ = W₂ := by
  cases W₁
  cases W₂
  cases hEll
  cases hNorm
  cases hFrob
  cases hMono
  rfl

/-- Arithmetic away-from-`ℓ` condition `w ∤ ℓ` on the prime `ℓ` and finite-place residue norm
`q_w`: `ℓ` is prime, `2 ≤ q_w`, and `gcd(ℓ, q_w) = 1`. -/
def IsAwayEll {E : Type*} [Field E] [NumberField E] {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (W : WeilDeligneParam E K n) : Prop :=
  Nat.Prime W.primeEll ∧ 2 ≤ W.residueNorm ∧ Nat.Coprime W.primeEll W.residueNorm

/-- Full admissibility predicate for a concrete `n`-dimensional matrix Weil-Deligne parameter at
a finite place `w ∤ ℓ`: positive rank `1 ≤ n`, away-from-`ℓ` arithmetic data `IsAwayEll W`, and
Deligne's commutation relation `Φ N = q_w • (N Φ)`. -/
def IsWeilDelignePair {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) : Prop :=
  1 ≤ n ∧ IsAwayEll W ∧
    W.frobOp.val * W.monodromyOp = (W.residueNorm : K) • (W.monodromyOp * W.frobOp.val)

/-- Nilpotency bound predicate `N^r = 0` on the monodromy matrix of `W`. -/
def HasNilpotencyBound {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) (r : ℕ) : Prop :=
  W.monodromyOp ^ r = 0

/-- The Frobenius matrix `W.frobOp.val` of any `WeilDeligneParam` has unit determinant in `K`. -/
theorem frobOp_isUnit_det {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    IsUnit W.frobOp.val.det :=
  (Matrix.GeneralLinearGroup.det W.frobOp).isUnit

/-- The Frobenius matrix `W.frobOp.val` has nonzero determinant over `K`. -/
theorem frobOp_det_ne_zero {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    W.frobOp.val.det ≠ 0 :=
  Matrix.GeneralLinearGroup.det_ne_zero W.frobOp

/-- Right inverse matrix identity `Φ * Φ⁻¹ = 1` for `W.frobOp`. -/
@[scoped simp]
theorem frobOp_mul_inv {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    W.frobOp.val * (W.frobOp⁻¹).val = 1 :=
  Units.mul_inv W.frobOp

/-- Left inverse matrix identity `Φ⁻¹ * Φ = 1` for `W.frobOp`. -/
@[scoped simp]
theorem frobOp_inv_mul {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    (W.frobOp⁻¹).val * W.frobOp.val = 1 :=
  Units.inv_mul W.frobOp

/-- Extracting primality of `ℓ` from `IsAwayEll W`. -/
theorem isAwayEll_prime {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W : WeilDeligneParam E K n} (hA : IsAwayEll W) :
    Nat.Prime W.primeEll :=
  hA.1

/-- Extracting `2 ≤ q_w` from `IsAwayEll W`. -/
theorem isAwayEll_two_le_norm {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W : WeilDeligneParam E K n} (hA : IsAwayEll W) :
    2 ≤ W.residueNorm :=
  hA.2.1

/-- Extracting coprimality `Nat.Coprime ℓ q_w` from `IsAwayEll W`. -/
theorem isAwayEll_coprime {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W : WeilDeligneParam E K n} (hA : IsAwayEll W) :
    Nat.Coprime W.primeEll W.residueNorm :=
  hA.2.2

/-- Under `IsAwayEll W`, the rational prime `ℓ` and residue norm `q_w` are distinct. -/
theorem isAwayEll_ell_ne_norm {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W : WeilDeligneParam E K n} (hA : IsAwayEll W) :
    W.primeEll ≠ W.residueNorm := by
  intro hEq
  have hcop : Nat.Coprime W.primeEll W.primeEll := hEq ▸ hA.2.2
  rw [Nat.coprime_self] at hcop
  exact hA.1.ne_one hcop

/-- Under `IsAwayEll W`, the cast `(W.residueNorm : K)` in characteristic zero is nonzero. -/
theorem residueNorm_cast_ne_zero {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W : WeilDeligneParam E K n} (hA : IsAwayEll W) :
    (W.residueNorm : K) ≠ 0 := by
  have hpos : W.residueNorm ≠ 0 := by
    have h2 := hA.2.1
    omega
  exact Nat.cast_ne_zero.mpr hpos

/-- Under `IsAwayEll W`, every positive power `(W.residueNorm : K) ^ k` (`1 ≤ k`) in
characteristic zero is strictly different from `1`. -/
theorem residueNorm_pow_ne_one {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W : WeilDeligneParam E K n} (hA : IsAwayEll W)
    {k : ℕ} (hk : 1 ≤ k) :
    (W.residueNorm : K) ^ k ≠ 1 := by
  have hgt1 : 1 < W.residueNorm ^ k := by
    have h2 : 1 < W.residueNorm := by
      have hle := hA.2.1
      omega
    exact one_lt_pow₀ h2 (by omega)
  intro hEq
  have hEqNat : (W.residueNorm ^ k : ℕ) = 1 := by
    have hCast : ((W.residueNorm ^ k : ℕ) : K) = (1 : ℕ) := by
      simpa using hEq
    exact Nat.cast_injective hCast
  omega

/-- Extracting `1 ≤ n` from `IsWeilDelignePair W`. -/
theorem isWeilDelignePair_one_le {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    1 ≤ n :=
  hW.1

/-- Extracting `IsAwayEll W` from `IsWeilDelignePair W`. -/
theorem isWeilDelignePair_awayEll {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    IsAwayEll W :=
  hW.2.1

/-- Extracting the Weil-Deligne matrix commutation law from `IsWeilDelignePair W`. -/
theorem isWeilDelignePair_comm {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    W.frobOp.val * W.monodromyOp = (W.residueNorm : K) • (W.monodromyOp * W.frobOp.val) :=
  hW.2.2

/-- Equivalence between Frobenius conjugation `Φ N Φ⁻¹ = q_w • N` and linear commutation
`Φ N = q_w • (N Φ)` using invertibility of `W.frobOp ∈ GL_n(K)`. -/
theorem conj_monodromy_eq_smul_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    W.frobOp.val * W.monodromyOp * (W.frobOp⁻¹).val =
        (W.residueNorm : K) • W.monodromyOp ↔
      W.frobOp.val * W.monodromyOp =
        (W.residueNorm : K) • (W.monodromyOp * W.frobOp.val) := by
  constructor
  · intro hConj
    calc
      W.frobOp.val * W.monodromyOp
          = (W.frobOp.val * W.monodromyOp * (W.frobOp⁻¹).val) * W.frobOp.val := by
            rw [Matrix.mul_assoc _ (W.frobOp⁻¹).val, frobOp_inv_mul, Matrix.mul_one]
      _ = (W.residueNorm : K) • (W.monodromyOp * W.frobOp.val) := by
            rw [hConj, Matrix.smul_mul]
  · intro hComm
    rw [hComm, Matrix.smul_mul, Matrix.mul_assoc, frobOp_mul_inv, Matrix.mul_one]

/-- Inverse Frobenius conjugation `Φ⁻¹ N Φ = q_w⁻¹ • N` for any valid `WeilDeligneParam`. -/
theorem inv_conj_monodromy_of_pair {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    (W.frobOp⁻¹).val * W.monodromyOp * W.frobOp.val =
      (W.residueNorm : K)⁻¹ • W.monodromyOp := by
  have hq : (W.residueNorm : K) ≠ 0 := residueNorm_cast_ne_zero hW.2.1
  have hLeft := congrArg ((W.frobOp⁻¹).val * ·) hW.2.2
  rw [← Matrix.mul_assoc, frobOp_inv_mul, Matrix.one_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc] at hLeft
  nth_rw 2 [hLeft]
  rw [inv_smul_smul₀ hq]

/-- Iterated Weil-Deligne power commutation: `Φ * N^k = q_w^k • (N^k * Φ)` for every `k : ℕ`. -/
theorem frobOp_mul_monodromyOp_pow {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) (k : ℕ) :
    W.frobOp.val * W.monodromyOp ^ k =
      ((W.residueNorm : K) ^ k) • (W.monodromyOp ^ k * W.frobOp.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, hW.2.2,
      Matrix.mul_smul, smul_smul, pow_succ, mul_comm ((W.residueNorm : K) ^ k),
      ← Matrix.mul_assoc]

/-- Conjugated power action: `Φ * N^k * Φ⁻¹ = q_w^k • N^k` for every `k : ℕ`. -/
theorem conj_monodromyOp_pow {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) (k : ℕ) :
    W.frobOp.val * W.monodromyOp ^ k * (W.frobOp⁻¹).val =
      ((W.residueNorm : K) ^ k) • W.monodromyOp ^ k := by
  rw [frobOp_mul_monodromyOp_pow hW k, Matrix.smul_mul, Matrix.mul_assoc, frobOp_mul_inv,
    Matrix.mul_one]

/-- **Deligne's Automatic Monodromy Trace-Power Vanishing Theorem**: for any valid Weil-Deligne
parameter `W` over a characteristic-zero field `K`, every positive power `N^k` (`1 ≤ k`) has
matrix trace `0` (forcing all eigenvalues of `N` in any splitting extension to vanish). -/
theorem trace_monodromyOp_pow_eq_zero {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.trace (W.monodromyOp ^ k) = 0 := by
  have hConj := congrArg Matrix.trace (conj_monodromyOp_pow hW k)
  have hTraceConj :
      Matrix.trace (W.frobOp.val * W.monodromyOp ^ k * (W.frobOp⁻¹).val) =
        Matrix.trace (W.monodromyOp ^ k) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, frobOp_inv_mul, Matrix.one_mul]
  rw [hTraceConj, Matrix.trace_smul, smul_eq_mul] at hConj
  have hDiff : (1 - (W.residueNorm : K) ^ k) * Matrix.trace (W.monodromyOp ^ k) = 0 := by
    linear_combination hConj
  have hNeOne : (W.residueNorm : K) ^ k ≠ 1 := residueNorm_pow_ne_one hW.2.1 hk
  have hSubNeZero : 1 - (W.residueNorm : K) ^ k ≠ 0 := sub_ne_zero.mpr hNeOne.symm
  exact (mul_eq_zero.mp hDiff).resolve_left hSubNeZero

/-- Specialization of Deligne's trace-power vanishing to `k = 1`: `Matrix.trace N = 0`. -/
theorem trace_monodromyOp_eq_zero {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    Matrix.trace W.monodromyOp = 0 := by
  simpa using trace_monodromyOp_pow_eq_zero hW (le_refl 1)

/-- Automatic singular monodromy theorem: for any valid Weil-Deligne parameter `W`, the
determinant of the monodromy matrix `W.monodromyOp` vanishes (`W.monodromyOp.det = 0`). -/
theorem det_monodromyOp_eq_zero {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    W.monodromyOp.det = 0 := by
  have hDet := congrArg Matrix.det hW.2.2
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at hDet
  have hFactor :
      W.frobOp.val.det * (1 - (W.residueNorm : K) ^ n) * W.monodromyOp.det = 0 := by
    linear_combination hDet
  have hDetFrob : W.frobOp.val.det ≠ 0 := frobOp_det_ne_zero W
  have hPowNe : (W.residueNorm : K) ^ n ≠ 1 := residueNorm_pow_ne_one hW.2.1 hW.1
  have hSubNe : 1 - (W.residueNorm : K) ^ n ≠ 0 := sub_ne_zero.mpr hPowNe.symm
  have hLeftNe : W.frobOp.val.det * (1 - (W.residueNorm : K) ^ n) ≠ 0 :=
    mul_ne_zero hDetFrob hSubNe
  exact (mul_eq_zero.mp hFactor).resolve_left hLeftNe

/-- Vanishing monodromy `N = 0` gives `HasNilpotencyBound W r` for every `1 ≤ r`. -/
theorem hasNilpotencyBound_of_eq_zero {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hZero : W.monodromyOp = 0) {r : ℕ} (hr : 1 ≤ r) :
    HasNilpotencyBound W r := by
  unfold HasNilpotencyBound
  rw [hZero, zero_pow (by omega)]

/-- Monotonicity of `HasNilpotencyBound`: `N^r = 0` and `r ≤ s` imply `N^s = 0`. -/
theorem hasNilpotencyBound_mono {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} {r s : ℕ} (hr : HasNilpotencyBound W r) (hrs : r ≤ s) :
    HasNilpotencyBound W s := by
  unfold HasNilpotencyBound at hr ⊢
  have hSplit : s = r + (s - r) := (Nat.add_sub_of_le hrs).symm
  rw [hSplit, pow_add, hr, zero_mul]

/-- Unconditional `2 × 2` Cayley-Hamilton helper: a `2 × 2` matrix of trace `0` and determinant
`0` has square `0`. -/
private theorem sq_eq_zero_of_trace_det_fin_two {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (hTr : Matrix.trace M = 0) (hDet : M.det = 0) :
    M ^ 2 = 0 := by
  have hTrExp : M 0 0 + M 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hTr
  have hDetExp : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hDet
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  fin_cases i
  · fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination M 0 0 * hTrExp - hDetExp
    · simp only [Fin.zero_eta, Fin.mk_one]
      linear_combination M 0 1 * hTrExp
  · fin_cases j
    · simp only [Fin.zero_eta, Fin.mk_one]
      linear_combination M 1 0 * hTrExp
    · simp only [Fin.mk_one]
      linear_combination M 1 1 * hTrExp - hDetExp

/-- **Deligne's Unconditional Rank-`2` Monodromy Nilpotency Theorem**: every valid rank-`2`
Weil-Deligne parameter `W` automatically satisfies `HasNilpotencyBound W 2` (`N^2 = 0`). -/
theorem hasNilpotencyBound_two_of_pair {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K]
    {W : WeilDeligneParam E K 2} (hW : IsWeilDelignePair W) :
    HasNilpotencyBound W 2 :=
  sq_eq_zero_of_trace_det_fin_two W.monodromyOp
    (trace_monodromyOp_eq_zero hW) (det_monodromyOp_eq_zero hW)

/-! ### 3. Full Weil-Deligne Intertwining Isomorphism, Duality, and Scalar Twists -/

/-- Explicit `GL_n(K)`-intertwining predicate between two Weil-Deligne parameters `W₁` and `W₂`:
matching rational prime `ℓ`, matching place norm `q_w`, `P Φ₁ P⁻¹ = Φ₂` in `GL_n(K)`, and
simultaneous monodromy conjugation `P N₁ P⁻¹ = N₂` in `M_n(K)`. -/
def IntertwinesWeilDeligne {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (W₁ W₂ : WeilDeligneParam E K n) : Prop :=
  W₁.primeEll = W₂.primeEll ∧ W₁.residueNorm = W₂.residueNorm ∧
    P * W₁.frobOp * P⁻¹ = W₂.frobOp ∧
    P.val * W₁.monodromyOp * (P⁻¹).val = W₂.monodromyOp

/-- Existence of a full Weil-Deligne isomorphism `W₁ ≅ W₂` intertwining both `(Φ, N)`. -/
def AreWeilDeligneIso {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W₁ W₂ : WeilDeligneParam E K n) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin n) K, IntertwinesWeilDeligne P W₁ W₂

/-- The identity matrix `1 ∈ GL_n(K)` intertwines every Weil-Deligne parameter with itself. -/
theorem intertwinesWeilDeligne_one {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    IntertwinesWeilDeligne 1 W W := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp
  · simp

/-- Symmetry of explicit `GL_n(K)` intertwining via `P⁻¹`. -/
theorem intertwinesWeilDeligne_symm {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : Matrix.GeneralLinearGroup (Fin n) K}
    {W₁ W₂ : WeilDeligneParam E K n} (hP : IntertwinesWeilDeligne P W₁ W₂) :
    IntertwinesWeilDeligne P⁻¹ W₂ W₁ := by
  rcases hP with ⟨hEll, hNorm, hFrob, hMono⟩
  refine ⟨hEll.symm, hNorm.symm, ?_, ?_⟩
  · rw [← hFrob]
    group
  · rw [← hMono, inv_inv]
    calc
      (P⁻¹).val * (P.val * W₁.monodromyOp * (P⁻¹).val) * P.val
          = ((P⁻¹).val * P.val) * W₁.monodromyOp * ((P⁻¹).val * P.val) := by
            simp only [Matrix.mul_assoc]
      _ = W₁.monodromyOp := by
            rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of explicit `GL_n(K)` intertwining via group multiplication `P₂ * P₁`. -/
theorem intertwinesWeilDeligne_trans {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {P₁ P₂ : Matrix.GeneralLinearGroup (Fin n) K}
    {W₁ W₂ W₃ : WeilDeligneParam E K n}
    (h₁ : IntertwinesWeilDeligne P₁ W₁ W₂) (h₂ : IntertwinesWeilDeligne P₂ W₂ W₃) :
    IntertwinesWeilDeligne (P₂ * P₁) W₁ W₃ := by
  rcases h₁ with ⟨hEll1, hNorm1, hFrob1, hMono1⟩
  rcases h₂ with ⟨hEll2, hNorm2, hFrob2, hMono2⟩
  refine ⟨hEll1.trans hEll2, hNorm1.trans hNorm2, ?_, ?_⟩
  · rw [← hFrob2, ← hFrob1]
    group
  · rw [← hMono2, ← hMono1, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]

/-- Reflexivity of `AreWeilDeligneIso`. -/
theorem areWeilDeligneIso_refl {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    AreWeilDeligneIso W W :=
  ⟨1, intertwinesWeilDeligne_one W⟩

/-- Symmetry of `AreWeilDeligneIso`. -/
theorem areWeilDeligneIso_symm {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) :
    AreWeilDeligneIso W₂ W₁ := by
  rcases hIso with ⟨P, hP⟩
  exact ⟨P⁻¹, intertwinesWeilDeligne_symm hP⟩

/-- Transitivity of `AreWeilDeligneIso`. -/
theorem areWeilDeligneIso_trans {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {W₁ W₂ W₃ : WeilDeligneParam E K n}
    (h₁ : AreWeilDeligneIso W₁ W₂) (h₂ : AreWeilDeligneIso W₂ W₃) :
    AreWeilDeligneIso W₁ W₃ := by
  rcases h₁ with ⟨P₁, hP₁⟩
  rcases h₂ with ⟨P₂, hP₂⟩
  exact ⟨P₂ * P₁, intertwinesWeilDeligne_trans hP₁ hP₂⟩

/-- Intertwining conjugation commutes with all powers `m : ℕ` of Frobenius:
`P * Φ₁^m * P⁻¹ = Φ₂^m`. -/
theorem intertwines_frobOp_pow {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : Matrix.GeneralLinearGroup (Fin n) K}
    {W₁ W₂ : WeilDeligneParam E K n} (hP : IntertwinesWeilDeligne P W₁ W₂) (m : ℕ) :
    P.val * W₁.frobOp.val ^ m * (P⁻¹).val = W₂.frobOp.val ^ m := by
  have hGrp : P * W₁.frobOp ^ m * P⁻¹ = W₂.frobOp ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih, ← hP.2.2.1]
      group
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val hGrp

/-- Intertwining conjugation commutes with all powers `k : ℕ` of monodromy:
`P * N₁^k * P⁻¹ = N₂^k`. -/
theorem intertwines_monodromyOp_pow {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : Matrix.GeneralLinearGroup (Fin n) K}
    {W₁ W₂ : WeilDeligneParam E K n} (hP : IntertwinesWeilDeligne P W₁ W₂) (k : ℕ) :
    P.val * W₁.monodromyOp ^ k * (P⁻¹).val = W₂.monodromyOp ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, ← hP.2.2.2]
    calc
      P.val * (W₁.monodromyOp ^ k * W₁.monodromyOp) * (P⁻¹).val
          = P.val * W₁.monodromyOp ^ k * ((P⁻¹).val * P.val) *
              W₁.monodromyOp * (P⁻¹).val := by
            rw [Units.inv_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P.val * W₁.monodromyOp ^ k * (P⁻¹).val *
            (P.val * W₁.monodromyOp * (P⁻¹).val) := by
            simp only [Matrix.mul_assoc]

/-- Full Weil-Deligne isomorphism preserves `IsAwayEll`. -/
theorem areWeilDeligneIso_awayEll_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) :
    IsAwayEll W₁ ↔ IsAwayEll W₂ := by
  rcases hIso with ⟨P, hEll, hNorm, _, _⟩
  unfold IsAwayEll
  rw [hEll, hNorm]

/-- Forward preservation of `IsWeilDelignePair` along `AreWeilDeligneIso`. -/
theorem areWeilDeligneIso_preserves_pair {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n}
    (hIso : AreWeilDeligneIso W₁ W₂) (h₁ : IsWeilDelignePair W₁) :
    IsWeilDelignePair W₂ := by
  have hAway₂ : IsAwayEll W₂ := (areWeilDeligneIso_awayEll_iff hIso).mp h₁.2.1
  rcases hIso with ⟨P, _, hNorm, hFrob, hMono⟩
  refine ⟨h₁.1, hAway₂, ?_⟩
  have hFrobVal : P.val * W₁.frobOp.val * (P⁻¹).val = W₂.frobOp.val := by
    simpa only [Units.val_mul] using congrArg Units.val hFrob
  rw [← hFrobVal, ← hMono, ← hNorm]
  calc
    (P.val * W₁.frobOp.val * (P⁻¹).val) * (P.val * W₁.monodromyOp * (P⁻¹).val)
        = P.val * (W₁.frobOp.val * (((P⁻¹).val * P.val) * W₁.monodromyOp)) * (P⁻¹).val := by
          simp only [Matrix.mul_assoc]
    _ = P.val * (W₁.frobOp.val * W₁.monodromyOp) * (P⁻¹).val := by
          rw [Units.inv_mul, Matrix.one_mul]
    _ = P.val * ((W₁.residueNorm : K) • (W₁.monodromyOp * W₁.frobOp.val)) * (P⁻¹).val := by
          rw [h₁.2.2]
    _ = (W₁.residueNorm : K) •
          (P.val * (W₁.monodromyOp * (((P⁻¹).val * P.val) * W₁.frobOp.val)) * (P⁻¹).val) := by
          rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = (W₁.residueNorm : K) •
          ((P.val * W₁.monodromyOp * (P⁻¹).val) *
            (P.val * W₁.frobOp.val * (P⁻¹).val)) := by
          simp only [Matrix.mul_assoc]

/-- Two `AreWeilDeligneIso`-isomorphic Weil-Deligne parameters satisfy `IsWeilDelignePair`
simultaneously. -/
theorem areWeilDeligneIso_pair_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) :
    IsWeilDelignePair W₁ ↔ IsWeilDelignePair W₂ :=
  ⟨areWeilDeligneIso_preserves_pair hIso,
    areWeilDeligneIso_preserves_pair (areWeilDeligneIso_symm hIso)⟩

/-- Full Weil-Deligne isomorphism preserves all Frobenius power traces `trace(Φ^m)`. -/
theorem areWeilDeligneIso_trace_frob_pow {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) (m : ℕ) :
    Matrix.trace (W₁.frobOp.val ^ m) = Matrix.trace (W₂.frobOp.val ^ m) := by
  rcases hIso with ⟨P, hP⟩
  rw [← intertwines_frobOp_pow hP m, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- Full Weil-Deligne isomorphism preserves the Frobenius determinant `det(Φ)`. -/
theorem areWeilDeligneIso_det_frob {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) :
    W₁.frobOp.val.det = W₂.frobOp.val.det := by
  rcases hIso with ⟨P, _, _, hFrob, _⟩
  have hVal : P.val * W₁.frobOp.val * (P⁻¹).val = W₂.frobOp.val := by
    simpa only [Units.val_mul] using congrArg Units.val hFrob
  rw [← hVal, Matrix.det_mul, Matrix.det_mul, mul_comm P.val.det, mul_assoc,
    ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one]

/-- Full Weil-Deligne isomorphism preserves vanishing of every monodromy power `N^k = 0`. -/
theorem areWeilDeligneIso_mono_pow_zero_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) (k : ℕ) :
    W₁.monodromyOp ^ k = 0 ↔ W₂.monodromyOp ^ k = 0 := by
  constructor
  · intro hZero
    rcases hIso with ⟨P, hP⟩
    rw [← intertwines_monodromyOp_pow hP k, hZero, Matrix.mul_zero, Matrix.zero_mul]
  · intro hZero
    rcases areWeilDeligneIso_symm hIso with ⟨Q, hQ⟩
    rw [← intertwines_monodromyOp_pow hQ k, hZero, Matrix.mul_zero, Matrix.zero_mul]

/-- Full Weil-Deligne isomorphism preserves nonvanishing `N^k ≠ 0` of every monodromy power. -/
theorem areWeilDeligneIso_mono_pow_ne_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) (k : ℕ) :
    W₁.monodromyOp ^ k ≠ 0 ↔ W₂.monodromyOp ^ k ≠ 0 :=
  not_congr (areWeilDeligneIso_mono_pow_zero_iff hIso k)

/-- Full Weil-Deligne isomorphism preserves `HasNilpotencyBound W r` for every `r : ℕ`. -/
theorem areWeilDeligneIso_nilpotency_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) (r : ℕ) :
    HasNilpotencyBound W₁ r ↔ HasNilpotencyBound W₂ r :=
  areWeilDeligneIso_mono_pow_zero_iff hIso r

/-- Contragredient (dual) Weil-Deligne parameter `(Φ⁻ᵀ, -Nᵀ)` of `W`, implementing Deligne's
contragredient representation `(ř, -Ň)` on dual matrices. -/
def dualWeilDeligne {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (W : WeilDeligneParam E K n) : WeilDeligneParam E K n where
  primeEll := W.primeEll
  residueNorm := W.residueNorm
  frobOp :=
    { val := (W.frobOp⁻¹).val.transpose
      inv := W.frobOp.val.transpose
      val_inv := by
        rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  monodromyOp := -W.monodromyOp.transpose

/-- Contragredient duality `dualWeilDeligne` is strictly involutive. -/
@[scoped simp]
theorem dualWeilDeligne_dualWeilDeligne {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    dualWeilDeligne (dualWeilDeligne W) = W := by
  apply weilDeligneParam_ext
  · rfl
  · rfl
  · apply Units.ext
    change ((dualWeilDeligne W).frobOp⁻¹).val.transpose = W.frobOp.val
    have hInv : ((dualWeilDeligne W).frobOp⁻¹).val = W.frobOp.val.transpose := rfl
    rw [hInv, Matrix.transpose_transpose]
  · change -(-W.monodromyOp.transpose).transpose = W.monodromyOp
    rw [Matrix.transpose_neg, neg_neg, Matrix.transpose_transpose]

/-- The contragredient Frobenius determinant equals `(det Φ)⁻¹`. -/
theorem dualWeilDeligne_det_frob {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    (dualWeilDeligne W).frobOp.val.det = (W.frobOp.val.det)⁻¹ := by
  change (W.frobOp⁻¹).val.transpose.det = (W.frobOp.val.det)⁻¹
  rw [Matrix.det_transpose]
  apply eq_inv_of_mul_eq_one_left
  rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]

/-- Contragredient duality preserves `HasNilpotencyBound` at every exponent `r : ℕ`. -/
theorem dualWeilDeligne_nilpotency_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) (r : ℕ) :
    HasNilpotencyBound (dualWeilDeligne W) r ↔ HasNilpotencyBound W r := by
  constructor
  · intro hDual
    have hD2 : (dualWeilDeligne (dualWeilDeligne W)).monodromyOp ^ r = 0 := by
      change (-(dualWeilDeligne W).monodromyOp.transpose) ^ r = 0
      rw [neg_pow, ← Matrix.transpose_pow, hDual, Matrix.transpose_zero, mul_zero]
    rwa [dualWeilDeligne_dualWeilDeligne] at hD2
  · intro hOrig
    unfold HasNilpotencyBound at hOrig ⊢
    change (-W.monodromyOp.transpose) ^ r = 0
    rw [neg_pow, ← Matrix.transpose_pow, hOrig, Matrix.transpose_zero, mul_zero]

/-- Contragredient duality preserves full Weil-Deligne isomorphism `AreWeilDeligneIso`. -/
theorem areWeilDeligneIso_dualWeilDeligne {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) :
    AreWeilDeligneIso (dualWeilDeligne W₁) (dualWeilDeligne W₂) := by
  rcases hIso with ⟨P, hEll, hNorm, hFrob, hMono⟩
  let Q : Matrix.GeneralLinearGroup (Fin n) K :=
    { val := (P⁻¹).val.transpose
      inv := P.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  refine ⟨Q, hEll, hNorm, ?_, ?_⟩
  · apply Units.ext
    have hInvFrob : (W₂.frobOp⁻¹).val = (P * W₁.frobOp⁻¹ * P⁻¹).val := by
      rw [← hFrob]
      exact congrArg Units.val (by group : (P * W₁.frobOp * P⁻¹)⁻¹ = P * W₁.frobOp⁻¹ * P⁻¹)
    change (P⁻¹).val.transpose * (W₁.frobOp⁻¹).val.transpose * P.val.transpose =
      (W₂.frobOp⁻¹).val.transpose
    rw [hInvFrob, Units.val_mul, Units.val_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]
  · change (P⁻¹).val.transpose * (-W₁.monodromyOp.transpose) * P.val.transpose =
      -W₂.monodromyOp.transpose
    rw [← hMono, Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]

/-- Helper identifying `Matrix.scalar (Fin n) x` with `x • 1`. -/
private theorem scalar_matrix_eq_smul_one {K : Type*} [Field K] {n : ℕ} (x : K) :
    Matrix.scalar (Fin n) x = x • (1 : Matrix (Fin n) (Fin n) K) := by
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

/-- Unramified scalar Frobenius twist `c • Φ` (`c ∈ Kˣ`) leaving monodromy `N` unchanged,
modeling unramified character twists such as `|det|_w^s`. -/
def scalarTwistWD {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (c : Kˣ) (W : WeilDeligneParam E K n) : WeilDeligneParam E K n where
  primeEll := W.primeEll
  residueNorm := W.residueNorm
  frobOp := Matrix.GeneralLinearGroup.scalar (Fin n) c * W.frobOp
  monodromyOp := W.monodromyOp

/-- Twisting by `1 : Kˣ` is the identity on `WeilDeligneParam`. -/
@[scoped simp]
theorem scalarTwistWD_one {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (W : WeilDeligneParam E K n) :
    scalarTwistWD 1 W = W := by
  apply weilDeligneParam_ext
  · rfl
  · rfl
  · simp [scalarTwistWD]
  · rfl

/-- Unramified scalar Frobenius twists compose multiplicatively in `Kˣ`. -/
theorem scalarTwistWD_mul {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (c₁ c₂ : Kˣ) (W : WeilDeligneParam E K n) :
    scalarTwistWD (c₁ * c₂) W = scalarTwistWD c₁ (scalarTwistWD c₂ W) := by
  apply weilDeligneParam_ext
  · rfl
  · rfl
  · simp [scalarTwistWD, map_mul, mul_assoc]
  · rfl

/-- Unramified scalar Frobenius twists preserve `IsWeilDelignePair` for every unit `c ∈ Kˣ`. -/
theorem isWeilDelignePair_scalarTwistWD {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (c : Kˣ) {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    IsWeilDelignePair (scalarTwistWD c W) := by
  refine ⟨hW.1, hW.2.1, ?_⟩
  change (Matrix.scalar (Fin n) c.val * W.frobOp.val) * W.monodromyOp =
    (W.residueNorm : K) • (W.monodromyOp * (Matrix.scalar (Fin n) c.val * W.frobOp.val))
  rw [scalar_matrix_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, hW.2.2, smul_comm]

/-- Contragredient duality `dualWeilDeligne` preserves `IsWeilDelignePair`: the two order
reversals `Φ ↦ Φ⁻¹` and `(A B)ᵀ = Bᵀ Aᵀ` combine so `(Φ⁻¹)ᵀ (-Nᵀ) = q_w • ((-Nᵀ) (Φ⁻¹)ᵀ)`. -/
theorem isWeilDelignePair_dualWeilDeligne {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {W : WeilDeligneParam E K n} (hW : IsWeilDelignePair W) :
    IsWeilDelignePair (dualWeilDeligne W) := by
  refine ⟨hW.1, hW.2.1, ?_⟩
  have hInv : W.monodromyOp * (W.frobOp⁻¹).val =
      (W.residueNorm : K) • ((W.frobOp⁻¹).val * W.monodromyOp) := by
    calc
      W.monodromyOp * (W.frobOp⁻¹).val
          = ((W.frobOp⁻¹).val * (W.frobOp.val * W.monodromyOp)) * (W.frobOp⁻¹).val := by
            rw [← Matrix.mul_assoc (W.frobOp⁻¹).val, frobOp_inv_mul, Matrix.one_mul]
      _ = (W.residueNorm : K) • ((W.frobOp⁻¹).val * W.monodromyOp) := by
            rw [hW.2.2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
              Matrix.mul_assoc W.monodromyOp, frobOp_mul_inv, Matrix.mul_one]
  have hTr := congrArg Matrix.transpose hInv
  rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul] at hTr
  change (W.frobOp⁻¹).val.transpose * (-W.monodromyOp.transpose) =
    (W.residueNorm : K) • (-W.monodromyOp.transpose * (W.frobOp⁻¹).val.transpose)
  rw [Matrix.mul_neg, Matrix.neg_mul, smul_neg, hTr]

/-! ### 4. Caraiani Full Compatibility Transfer Theorem -/

/-- Unramified scalar Frobenius twists preserve `AreWeilDeligneIso` (modeling invariance of exact
local-global Weil-Deligne matching under `|det|_w^s` determinant shifts). -/
theorem areWeilDeligneIso_scalarTwistWD {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (c : Kˣ) {W₁ W₂ : WeilDeligneParam E K n} (hIso : AreWeilDeligneIso W₁ W₂) :
    AreWeilDeligneIso (scalarTwistWD c W₁) (scalarTwistWD c W₂) := by
  rcases hIso with ⟨P, hEll, hNorm, hFrob, hMono⟩
  refine ⟨P, hEll, hNorm, ?_, hMono⟩
  change P * (Matrix.GeneralLinearGroup.scalar (Fin n) c * W₁.frobOp) * P⁻¹ =
    Matrix.GeneralLinearGroup.scalar (Fin n) c * W₂.frobOp
  rw [← mul_assoc P, ← Matrix.GeneralLinearGroup.scalar_commute c P,
    mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin n) c),
    mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin n) c), hFrob]

/-- Transfer of `IsWeilDelignePair` from the automorphic local Langlands parameter `automorphicWD`
to the Galois Weil-Deligne parameter `galoisWD` across `AreWeilDeligneIso`. -/
theorem caraiani_galois_valid {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {galoisWD automorphicWD : WeilDeligneParam E K n}
    (hIso : AreWeilDeligneIso galoisWD automorphicWD) (hAuto : IsWeilDelignePair automorphicWD) :
    IsWeilDelignePair galoisWD :=
  (areWeilDeligneIso_pair_iff hIso).mpr hAuto

/-- **Caraiani Unramified Monodromy Criterion**: under full Weil-Deligne matching
`AreWeilDeligneIso galoisWD automorphicWD`, the Galois monodromy operator vanishes if and only if
the shifted local Langlands monodromy operator vanishes. -/
theorem caraiani_unramified_monodromy_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {galoisWD automorphicWD : WeilDeligneParam E K n}
    (hIso : AreWeilDeligneIso galoisWD automorphicWD) :
    galoisWD.monodromyOp = 0 ↔ automorphicWD.monodromyOp = 0 := by
  simpa only [pow_one] using areWeilDeligneIso_mono_pow_zero_iff hIso 1

/-- Exact transfer of nilpotency bounds `HasNilpotencyBound · r` across full Weil-Deligne
matching `AreWeilDeligneIso galoisWD automorphicWD`. -/
theorem caraiani_nilpotency_bound_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {galoisWD automorphicWD : WeilDeligneParam E K n}
    (hIso : AreWeilDeligneIso galoisWD automorphicWD) (r : ℕ) :
    HasNilpotencyBound galoisWD r ↔ HasNilpotencyBound automorphicWD r :=
  areWeilDeligneIso_nilpotency_iff hIso r

/-- **Caraiani Regular Unipotent Monodromy Transfer** (`2 ≤ n`): if `automorphicWD` is valid and
regular unipotent (`automorphicWD.monodromyOp ^ (n - 1) ≠ 0`), then `galoisWD` has nonvanishing
`(n - 1)`-st monodromy power, nonzero monodromy `galoisWD.monodromyOp ≠ 0`, and vanishing top
monodromy trace `Matrix.trace (galoisWD.monodromyOp ^ (n - 1)) = 0`. -/
theorem caraiani_regular_unipotent_transfer {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {galoisWD automorphicWD : WeilDeligneParam E K n}
    (hIso : AreWeilDeligneIso galoisWD automorphicWD)
    (hAuto : IsWeilDelignePair automorphicWD)
    (hReg : automorphicWD.monodromyOp ^ (n - 1) ≠ 0) :
    galoisWD.monodromyOp ^ (n - 1) ≠ 0 ∧
      galoisWD.monodromyOp ≠ 0 ∧
      Matrix.trace (galoisWD.monodromyOp ^ (n - 1)) = 0 := by
  have hGalValid : IsWeilDelignePair galoisWD := caraiani_galois_valid hIso hAuto
  have hGalPow : galoisWD.monodromyOp ^ (n - 1) ≠ 0 :=
    (areWeilDeligneIso_mono_pow_ne_iff hIso (n - 1)).mpr hReg
  have hSubPos : 1 ≤ n - 1 := by omega
  have hGalNe : galoisWD.monodromyOp ≠ 0 := by
    intro hZero
    apply hGalPow
    rw [hZero, zero_pow (by omega)]
  have hTrace : Matrix.trace (galoisWD.monodromyOp ^ (n - 1)) = 0 :=
    trace_monodromyOp_pow_eq_zero hGalValid hSubPos
  exact ⟨hGalPow, hGalNe, hTrace⟩

/-- Bidirectional regular unipotence equivalence (`2 ≤ n`) and top-power trace vanishing across
Caraiani's full Weil-Deligne isomorphism. -/
theorem caraiani_regular_unipotent_iff {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {galoisWD automorphicWD : WeilDeligneParam E K n}
    (hIso : AreWeilDeligneIso galoisWD automorphicWD)
    (hAuto : IsWeilDelignePair automorphicWD) :
    (galoisWD.monodromyOp ^ (n - 1) ≠ 0 ↔ automorphicWD.monodromyOp ^ (n - 1) ≠ 0) ∧
      Matrix.trace (galoisWD.monodromyOp ^ (n - 1)) = 0 := by
  have hGalValid : IsWeilDelignePair galoisWD := caraiani_galois_valid hIso hAuto
  have hSubPos : 1 ≤ n - 1 := by omega
  exact ⟨areWeilDeligneIso_mono_pow_ne_iff hIso (n - 1),
    trace_monodromyOp_pow_eq_zero hGalValid hSubPos⟩

/-- **Caraiani Full Weil-Deligne Compatibility Transfer Theorem** (Caraiani 2012, Theorem 1.1):
given an exact Weil-Deligne isomorphism `AreWeilDeligneIso galoisWD automorphicWD` between the
Frobenius-semisimplified local Galois Weil-Deligne parameter `WD(r_{ℓ, ι}(Π)|_{G_{E_w}})^{F-ss}`
and the `(1 - n) / 2`-shifted local Langlands parameter `ι⁻¹ rec_{E_w}(Π_w ⊗ |det|^((1 - n) / 2))`
at a place `w ∤ ℓ` of a number field `E`, validity of `automorphicWD` transfers to `galoisWD`,
unramified monodromy vanishing (`N = 0`) matches in both directions, every monodromy power
vanishing (`N^k = 0`) matches identically, and all Frobenius power traces agree. -/
theorem caraiani_weil_deligne_transfer {E : Type*} [Field E] [NumberField E]
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (galoisWD automorphicWD : WeilDeligneParam E K n)
    (hIso : AreWeilDeligneIso galoisWD automorphicWD)
    (hAuto : IsWeilDelignePair automorphicWD) :
    IsWeilDelignePair galoisWD ∧
      (galoisWD.monodromyOp = 0 ↔ automorphicWD.monodromyOp = 0) ∧
      (∀ k : ℕ, galoisWD.monodromyOp ^ k = 0 ↔ automorphicWD.monodromyOp ^ k = 0) ∧
      (∀ m : ℕ, Matrix.trace (galoisWD.frobOp.val ^ m) =
        Matrix.trace (automorphicWD.frobOp.val ^ m)) :=
  ⟨caraiani_galois_valid hIso hAuto,
    caraiani_unramified_monodromy_iff hIso,
    areWeilDeligneIso_mono_pow_zero_iff hIso,
    areWeilDeligneIso_trace_frob_pow hIso⟩

/-! ### 5. Closed Ground Realizations, Monodromy Separation, and `w ∣ ℓ` Obstruction -/

/-- Closed ground realization 1: rank-`2` Steinberg Weil-Deligne parameter over `E = ℚ`, `K = ℚ`
at `ℓ = 3`, `q_w = 2` (`3 ∤ 2`), with Frobenius `diag(2, 1)` and upper-triangular monodromy
`E_{0, 1}`. -/
def steinbergRankTwoWD : WeilDeligneParam ℚ ℚ 2 where
  primeEll := 3
  residueNorm := 2
  frobOp :=
    { val := Matrix.diagonal ![2, 1]
      inv := Matrix.diagonal ![1 / 2, 1]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        apply congrArg Matrix.diagonal
        funext i
        fin_cases i
        · norm_num
        · norm_num
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        apply congrArg Matrix.diagonal
        funext i
        fin_cases i
        · norm_num
        · norm_num }
  monodromyOp := Matrix.of ![![0, 1], ![0, 0]]

/-- `steinbergRankTwoWD` satisfies the arithmetic away-from-`ℓ` condition (`ℓ = 3`, `q_w = 2`). -/
theorem isAwayEll_steinbergRankTwoWD : IsAwayEll steinbergRankTwoWD := by
  unfold IsAwayEll steinbergRankTwoWD
  norm_num

/-- `steinbergRankTwoWD` is an admissible rank-`2` Weil-Deligne parameter (`Φ N = 2 • (N Φ)`). -/
theorem isWeilDelignePair_steinbergRankTwoWD : IsWeilDelignePair steinbergRankTwoWD := by
  refine ⟨by norm_num, isAwayEll_steinbergRankTwoWD, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i
  · fin_cases j
    · norm_num [steinbergRankTwoWD, Matrix.diagonal]
    · norm_num [steinbergRankTwoWD, Matrix.diagonal]
  · fin_cases j
    · norm_num [steinbergRankTwoWD, Matrix.diagonal]
    · norm_num [steinbergRankTwoWD, Matrix.diagonal]

/-- Upper-right entry evaluation `N_{0, 1} = 1` for `steinbergRankTwoWD`. -/
@[scoped simp]
theorem steinbergRankTwoWD_mono_entry : steinbergRankTwoWD.monodromyOp 0 1 = 1 :=
  rfl

/-- The Steinberg rank-`2` monodromy operator is nonzero (`N ≠ 0`). -/
theorem steinbergRankTwoWD_mono_ne_zero : steinbergRankTwoWD.monodromyOp ≠ 0 := by
  intro hZero
  have h01 : steinbergRankTwoWD.monodromyOp 0 1 = 0 := by
    rw [hZero, Matrix.zero_apply]
  norm_num [steinbergRankTwoWD] at h01

/-- The Steinberg rank-`2` monodromy operator has nilpotency index `2` (`N^2 = 0`). -/
theorem hasNilpotencyBound_steinbergRankTwoWD : HasNilpotencyBound steinbergRankTwoWD 2 :=
  hasNilpotencyBound_two_of_pair isWeilDelignePair_steinbergRankTwoWD

/-- Exact Frobenius trace (`3`) and determinant (`2`) of `steinbergRankTwoWD`. -/
theorem steinbergRankTwoWD_frob_trace_det :
    Matrix.trace steinbergRankTwoWD.frobOp.val = 3 ∧
      steinbergRankTwoWD.frobOp.val.det = 2 := by
  constructor
  · simp [steinbergRankTwoWD, Matrix.trace, Fin.sum_univ_two]
    norm_num
  · simp [steinbergRankTwoWD]

/-- Explicit non-identity diagonal basis-change matrix `diag(3, 1) ∈ GL_2(ℚ)` rescaling the
Steinberg monodromy generator while commuting with `diag(2, 1)`. -/
def steinbergScaleGL : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.diagonal ![3, 1]
  inv := Matrix.diagonal ![1 / 3, 1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i
    · norm_num
    · norm_num
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    fin_cases i
    · norm_num
    · norm_num

/-- Determinant evaluation `det(steinbergScaleGL) = 3` (hence `steinbergScaleGL ≠ 1`). -/
theorem steinbergScaleGL_det : steinbergScaleGL.val.det = 3 := by
  simp [steinbergScaleGL]

/-- The basis-change matrix `steinbergScaleGL` is strictly non-identity in `GL_2(ℚ)`. -/
theorem steinbergScaleGL_ne_one : steinbergScaleGL ≠ 1 := by
  intro hOne
  have hDet : steinbergScaleGL.val.det = (1 : Matrix (Fin 2) (Fin 2) ℚ).det :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => g.val.det) hOne
  rw [steinbergScaleGL_det, Matrix.det_one] at hDet
  norm_num at hDet

/-- Rescaled rank-`2` Steinberg Weil-Deligne parameter (`N = 3 E_{0, 1}`) isomorphic to
`steinbergRankTwoWD` via the non-identity intertwiner `steinbergScaleGL`. -/
def scaledSteinbergWD : WeilDeligneParam ℚ ℚ 2 where
  primeEll := 3
  residueNorm := 2
  frobOp := steinbergRankTwoWD.frobOp
  monodromyOp := Matrix.of ![![0, 3], ![0, 0]]

/-- Non-identity intertwining realization: `steinbergScaleGL` intertwines `steinbergRankTwoWD`
with `scaledSteinbergWD`. -/
theorem intertwines_steinberg_scaled :
    IntertwinesWeilDeligne steinbergScaleGL steinbergRankTwoWD scaledSteinbergWD := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · apply Units.ext
    change steinbergScaleGL.val * steinbergRankTwoWD.frobOp.val * (steinbergScaleGL⁻¹).val =
      scaledSteinbergWD.frobOp.val
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · fin_cases j
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
    · fin_cases j
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · fin_cases j
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
    · fin_cases j
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
      · norm_num [steinbergScaleGL, steinbergRankTwoWD, scaledSteinbergWD,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

/-- Full Weil-Deligne isomorphism `AreWeilDeligneIso steinbergRankTwoWD scaledSteinbergWD`. -/
theorem areWeilDeligneIso_steinberg_scaled :
    AreWeilDeligneIso steinbergRankTwoWD scaledSteinbergWD :=
  ⟨steinbergScaleGL, intertwines_steinberg_scaled⟩

/-- `scaledSteinbergWD` is an admissible Weil-Deligne parameter via isomorphism transfer. -/
theorem isWeilDelignePair_scaledSteinberg : IsWeilDelignePair scaledSteinbergWD :=
  areWeilDeligneIso_preserves_pair areWeilDeligneIso_steinberg_scaled
    isWeilDelignePair_steinbergRankTwoWD

/-- `steinbergRankTwoWD` and `scaledSteinbergWD` are distinct raw matrix records despite being
`AreWeilDeligneIso`-isomorphic. -/
theorem steinbergRankTwoWD_ne_scaled : steinbergRankTwoWD ≠ scaledSteinbergWD := by
  intro hEq
  have h01 : steinbergRankTwoWD.monodromyOp 0 1 = scaledSteinbergWD.monodromyOp 0 1 :=
    congrArg (fun W => W.monodromyOp 0 1) hEq
  norm_num [steinbergRankTwoWD, scaledSteinbergWD] at h01

/-- Closed ground realization 2a: rank-`2` unramified principal-series Weil-Deligne parameter
over `ℚ` at `ℓ = 3`, `q_w = 2` with the exact same Frobenius `diag(2, 1)` as
`steinbergRankTwoWD` and vanishing monodromy `N = 0`. -/
def unramifiedRankTwoWD : WeilDeligneParam ℚ ℚ 2 where
  primeEll := 3
  residueNorm := 2
  frobOp := steinbergRankTwoWD.frobOp
  monodromyOp := 0

/-- `unramifiedRankTwoWD` satisfies `IsWeilDelignePair`. -/
theorem isWeilDelignePair_unramifiedRankTwoWD : IsWeilDelignePair unramifiedRankTwoWD := by
  refine ⟨by norm_num, isAwayEll_steinbergRankTwoWD, ?_⟩
  simp [unramifiedRankTwoWD]

/-- Vanishing monodromy evaluation `unramifiedRankTwoWD.monodromyOp = 0`. -/
@[scoped simp]
theorem unramifiedRankTwoWD_mono_eq_zero : unramifiedRankTwoWD.monodromyOp = 0 :=
  rfl

/-- `unramifiedRankTwoWD` and `steinbergRankTwoWD` share the exact same Frobenius operator. -/
theorem unramified_eq_steinberg_frobOp :
    unramifiedRankTwoWD.frobOp = steinbergRankTwoWD.frobOp :=
  rfl

/-- `unramifiedRankTwoWD` and `steinbergRankTwoWD` have identical Frobenius power traces
`Matrix.trace (Φ^m)` for every `m : ℕ`. -/
theorem unramified_eq_steinberg_frob_traces (m : ℕ) :
    Matrix.trace (unramifiedRankTwoWD.frobOp.val ^ m) =
      Matrix.trace (steinbergRankTwoWD.frobOp.val ^ m) :=
  rfl

/-- Despite sharing identical Frobenius operators and traces, `unramifiedRankTwoWD` and
`steinbergRankTwoWD` are NOT Weil-Deligne isomorphic (`N = 0` vs `N ≠ 0`). -/
theorem not_iso_unramified_steinberg :
    ¬ AreWeilDeligneIso unramifiedRankTwoWD steinbergRankTwoWD := by
  intro hIso
  have hZeroIff := caraiani_unramified_monodromy_iff hIso
  exact steinbergRankTwoWD_mono_ne_zero (hZeroIff.mp unramifiedRankTwoWD_mono_eq_zero)

/-- **Caraiani vs. Shin / Harris-Taylor Monodromy Separation Theorem**: there exist two valid
rank-`2` Weil-Deligne parameters over `ℚ` at `(ℓ, q_w) = (3, 2)` whose Frobenius operators have
identical traces in all powers `m : ℕ`, yet are non-isomorphic as full Weil-Deligne parameters. -/
theorem monodromy_separation_rank_two :
    IsWeilDelignePair unramifiedRankTwoWD ∧
      IsWeilDelignePair steinbergRankTwoWD ∧
      (∀ m : ℕ, Matrix.trace (unramifiedRankTwoWD.frobOp.val ^ m) =
        Matrix.trace (steinbergRankTwoWD.frobOp.val ^ m)) ∧
      ¬ AreWeilDeligneIso unramifiedRankTwoWD steinbergRankTwoWD :=
  ⟨isWeilDelignePair_unramifiedRankTwoWD,
    isWeilDelignePair_steinbergRankTwoWD,
    unramified_eq_steinberg_frob_traces,
    not_iso_unramified_steinberg⟩

/-- Closed ground realization 2b: rank-`3` regular unipotent Weil-Deligne parameter over `ℚ` at
`ℓ = 5`, `q_w = 2` (`5 ∤ 2`), with Frobenius `diag(4, 2, 1)` and single Jordan block
`E_{0, 1} + E_{1, 2}` (`N^2 ≠ 0`, `N^3 = 0`). -/
def regularRankThreeWD : WeilDeligneParam ℚ ℚ 3 where
  primeEll := 5
  residueNorm := 2
  frobOp :=
    { val := Matrix.diagonal ![4, 2, 1]
      inv := Matrix.diagonal ![1 / 4, 1 / 2, 1]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        apply congrArg Matrix.diagonal
        funext i
        fin_cases i
        · norm_num
        · norm_num
        · norm_num
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        apply congrArg Matrix.diagonal
        funext i
        fin_cases i
        · norm_num
        · norm_num
        · norm_num }
  monodromyOp := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

/-- `regularRankThreeWD` satisfies `IsAwayEll` (`ℓ = 5`, `q_w = 2`, `gcd(5, 2) = 1`). -/
theorem isAwayEll_regularRankThreeWD : IsAwayEll regularRankThreeWD := by
  unfold IsAwayEll regularRankThreeWD
  norm_num

/-- `regularRankThreeWD` is an admissible rank-`3` Weil-Deligne parameter (`Φ N = 2 • (N Φ)`). -/
theorem isWeilDelignePair_regularRankThreeWD : IsWeilDelignePair regularRankThreeWD := by
  refine ⟨by norm_num, isAwayEll_regularRankThreeWD, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i
  · fin_cases j
    · norm_num [regularRankThreeWD, Matrix.diagonal]
    · norm_num [regularRankThreeWD, Matrix.diagonal]
    · norm_num [regularRankThreeWD, Matrix.diagonal]
  · fin_cases j
    · norm_num [regularRankThreeWD, Matrix.diagonal]
    · norm_num [regularRankThreeWD, Matrix.diagonal]
    · norm_num [regularRankThreeWD, Matrix.diagonal]
  · fin_cases j
    · norm_num [regularRankThreeWD, Matrix.diagonal]
    · norm_num [regularRankThreeWD, Matrix.diagonal]
    · norm_num [regularRankThreeWD, Matrix.diagonal]

/-- Top corner entry evaluation `(N^2)_{0, 2} = 1` for `regularRankThreeWD`. -/
theorem regularRankThreeWD_sq_entry : (regularRankThreeWD.monodromyOp ^ 2) 0 2 = 1 := by
  simp [regularRankThreeWD, sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- Regular unipotence of `regularRankThreeWD`: `N^(3 - 1) = N^2 ≠ 0`. -/
theorem regularRankThreeWD_sq_ne_zero : regularRankThreeWD.monodromyOp ^ 2 ≠ 0 := by
  intro hZero
  have h02 : (regularRankThreeWD.monodromyOp ^ 2) 0 2 = 0 := by
    rw [hZero, Matrix.zero_apply]
  rw [regularRankThreeWD_sq_entry] at h02
  exact one_ne_zero h02

/-- Nilpotency bound `N^3 = 0` (`HasNilpotencyBound regularRankThreeWD 3`) for the rank-`3`
regular unipotent realization. -/
theorem hasNilpotencyBound_regularRankThreeWD : HasNilpotencyBound regularRankThreeWD 3 := by
  unfold HasNilpotencyBound
  rw [pow_succ regularRankThreeWD.monodromyOp 2, sq]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · fin_cases j
    · norm_num [regularRankThreeWD]
    · norm_num [regularRankThreeWD]
    · norm_num [regularRankThreeWD]
  · fin_cases j
    · norm_num [regularRankThreeWD]
    · norm_num [regularRankThreeWD]
    · norm_num [regularRankThreeWD]
  · fin_cases j
    · norm_num [regularRankThreeWD]
    · norm_num [regularRankThreeWD]
    · norm_num [regularRankThreeWD]

/-- Non-coprime `w ∣ ℓ` boundary configuration (`ℓ = 2`, `q_w = 2`): carries the same matrix
operators as `steinbergRankTwoWD` at a place dividing the residual characteristic `ℓ = 2`, where
away-from-`ℓ` Weil-Deligne compatibility gives way to `p`-adic Hodge theory. -/
def ramifiedEllWD : WeilDeligneParam ℚ ℚ 2 where
  primeEll := 2
  residueNorm := 2
  frobOp := steinbergRankTwoWD.frobOp
  monodromyOp := steinbergRankTwoWD.monodromyOp

/-- Positive matrix commutation evaluation for `ramifiedEllWD`: the linear operators still
satisfy `Φ N = q_w • (N Φ)` over `ℚ`. -/
theorem ramifiedEllWD_comm :
    ramifiedEllWD.frobOp.val * ramifiedEllWD.monodromyOp =
      (ramifiedEllWD.residueNorm : ℚ) • (ramifiedEllWD.monodromyOp * ramifiedEllWD.frobOp.val) :=
  isWeilDelignePair_steinbergRankTwoWD.2.2

/-- Positive nilpotency bound `N^2 = 0` (`HasNilpotencyBound ramifiedEllWD 2`) for
`ramifiedEllWD`. -/
theorem hasNilpotencyBound_ramifiedEllWD : HasNilpotencyBound ramifiedEllWD 2 :=
  hasNilpotencyBound_steinbergRankTwoWD

/-- Non-coprime obstruction (`w ∣ ℓ`): `ramifiedEllWD` fails `IsAwayEll` since `gcd(2, 2) = 2`. -/
theorem not_isAwayEll_ramifiedEllWD : ¬ IsAwayEll ramifiedEllWD := by
  intro hAway
  have hCop : Nat.Coprime 2 2 := hAway.2.2
  rw [Nat.coprime_self] at hCop
  norm_num at hCop

/-- Non-coprime obstruction (`w ∣ ℓ`): `ramifiedEllWD` fails `IsWeilDelignePair`. -/
theorem not_isWeilDelignePair_ramifiedEllWD : ¬ IsWeilDelignePair ramifiedEllWD := by
  intro hValid
  exact not_isAwayEll_ramifiedEllWD hValid.2.1

end NumberTheory.GaloisRepresentations.WeilDeligneMatch
