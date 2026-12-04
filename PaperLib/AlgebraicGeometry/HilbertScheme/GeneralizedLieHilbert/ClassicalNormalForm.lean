module

public import PaperLib.AlgebraicGeometry.HilbertScheme.GeneralizedLieHilbert.Basic
public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelComplexStructures

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Classical Principal Nilpotents, Slices, and `sl_3` Non-Cyclic Witness

This module constructs the explicit principal nilpotent elements and Kostant slices in classical
Lie algebras of types `A_{n-1}` (`sl_n`), `B_n` (`so_{2n+1}`), and `C_n` (`sp_{2n}`), establishes
their bilinear skew-symmetry, tracelessness, nilpotency indices, and cyclic vectors for `(f, 0)`
in types `B_n` and `C_n`, and provides an explicit regular zero-fiber commuting pair in `sl_3`
admitting no cyclic vector, all proved under standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.slPrincipalNilpotent`, `AlgebraicGeometry.slPrincipalSlice`: type `A_{n-1}`
  principal nilpotent and traceless companion slice.
* `AlgebraicGeometry.antiDiagForm`, `AlgebraicGeometry.soOddPrincipalNilpotent`: anti-diagonal
  symmetric bilinear form and type `B_n` principal nilpotent in `so_{2n+1}`.
* `AlgebraicGeometry.stdSymplecticFormMatrix`, `AlgebraicGeometry.spPrincipalNilpotent`: standard
  `2n × 2n` skew-symmetric symplectic matrix over an arbitrary ring `R` (with compatibility alias
  `AlgebraicGeometry.stdSymplecticForm` and real comparison lemma
  `AlgebraicGeometry.dotProduct_stdSymplecticFormMatrix_mulVec_eq_siegel` linking it with
  `SiegelGeometry.stdSymplecticForm`) and type `C_n` principal nilpotent in `sp_{2n}`.
* `AlgebraicGeometry.sl3NonCyclicWitnessA`, `AlgebraicGeometry.sl3NonCyclicWitnessB`: matrix
  units `(E_{0, 1}, E_{0, 2})` forming a non-cyclic regular zero-fiber pair in `sl_3`.
-/

public section


open PaperLib
namespace AlgebraicGeometry

open scoped BigOperators Matrix
open LieAlgebra

/-! ### Section 1: Classical principal nilpotents and slices (types A, B, C) -/

section ClassicalNormalForms

private def signChainCoeff (n : ℕ) (R : Type*) [Ring R] (k : ℕ) : R :=
  ((List.range k).map fun r ↦ if r < n then (1 : R) else -1).prod

private theorem signChainCoeff_ne_zero (n : ℕ) (K : Type*) [Field K] (k : ℕ) :
    signChainCoeff n K k ≠ 0 := by
  induction k with
  | zero => simp [signChainCoeff]
  | succ k ih =>
    simp only [signChainCoeff, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton] at ih ⊢
    refine mul_ne_zero ih ?_
    split_ifs <;> norm_num

private theorem mulVec_pm_one_smul {m p : ℕ} {R : Type*} [Ring R] (M : Matrix (Fin m) (Fin p) R)
    (b : Prop) [Decidable b] (v : Fin p → R) :
    M *ᵥ ((if b then (1 : R) else -1) • v) = (if b then (1 : R) else -1) • (M *ᵥ v) := by
  split_ifs <;> simp [Matrix.mulVec_neg]

private theorem mulVec_signChain_smul {m p : ℕ} {R : Type*} [Ring R] (M : Matrix (Fin m) (Fin p) R)
    (n a k : ℕ) (v : Fin p → R) :
    M *ᵥ (((List.range k).map fun r ↦ if a + r < n then (1 : R) else -1).prod • v) =
      ((List.range k).map fun r ↦ if a + r < n then (1 : R) else -1).prod • (M *ᵥ v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_smul, ih, mulVec_pm_one_smul, ← mul_smul]

/-! #### Type `A_{n-1}` (`sl_n`) -/

/-- The principal nilpotent matrix `f ∈ sl_n(R)` with `1` on the first subdiagonal and `0`
elsewhere. -/
def slPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0

/-- Unfolding identity for `slPrincipalNilpotent`. -/
theorem slPrincipalNilpotent_def (n : ℕ) (R : Type*) [Ring R] :
    slPrincipalNilpotent n R = Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `slPrincipalNilpotent`. -/
@[simp]
theorem slPrincipalNilpotent_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin n) :
    slPrincipalNilpotent n R i j = if i.1 = j.1 + 1 then 1 else 0 := by rfl

/-- `slPrincipalNilpotent n R` is traceless. -/
@[simp]
theorem trace_slPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] :
    (slPrincipalNilpotent n R).trace = 0 := by
  rw [Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ by simp

private theorem slPrincipalNilpotent_pow_apply (n : ℕ) (R : Type*) [Ring R] (k : ℕ) (i j : Fin n) :
    (slPrincipalNilpotent n R ^ k) i j = if i.1 = j.1 + k then 1 else 0 := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; simp [Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, slPrincipalNilpotent_apply, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
      · simp only [show i.1 = j.1 + 1 + k by omega, ↓reduceIte]
      · intro l _ hl
        have hl' : l.1 ≠ j.1 + 1 := fun h0 ↦ hl (Fin.ext h0)
        simp only [hl', ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h1 h2 <;> first | rfl | omega

/-- `slPrincipalNilpotent n R` is nilpotent of index at most `n`. -/
theorem slPrincipalNilpotent_pow_eq_zero (n : ℕ) (R : Type*) [Ring R] :
    slPrincipalNilpotent n R ^ n = 0 := by
  ext i j
  rw [slPrincipalNilpotent_pow_apply, Matrix.zero_apply]
  have hlt : i.1 < n := i.2
  exact ite_eq_right_iff.mpr (by omega)

/-- The principal Kostant slice in `sl_n(R)`: the traceless companion matrix parameterized by
`t : Fin n → R` with `t_0` forced to `0`. -/
def slPrincipalSlice (n : ℕ) (R : Type*) [Ring R] (t : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0)
    else if i.1 + 1 < n then t ⟨n - 1 - i.1, by omega⟩
    else 0

/-- Unfolding identity for `slPrincipalSlice`. -/
theorem slPrincipalSlice_def (n : ℕ) (R : Type*) [Ring R] (t : Fin n → R) :
    slPrincipalSlice n R t = Matrix.of fun i j ↦
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0)
      else if i.1 + 1 < n then t ⟨n - 1 - i.1, by omega⟩
      else 0 := by rfl

/-- Entrywise evaluation of `slPrincipalSlice`. -/
@[simp]
theorem slPrincipalSlice_apply (n : ℕ) (R : Type*) [Ring R] (t : Fin n → R) (i j : Fin n) :
    slPrincipalSlice n R t i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0)
      else if i.1 + 1 < n then t ⟨n - 1 - i.1, by omega⟩
      else 0 := by rfl

/-- Specializing `slPrincipalSlice` to `t = 0` recovers `slPrincipalNilpotent`. -/
@[simp]
theorem slPrincipalSlice_zero (n : ℕ) (R : Type*) [Ring R] :
    slPrincipalSlice n R 0 = slPrincipalNilpotent n R := by
  ext i j; rw [slPrincipalSlice_apply, slPrincipalNilpotent_apply]
  simp only [Pi.zero_apply]
  split_ifs <;> first | rfl | omega

/-- Every matrix in `slPrincipalSlice n R t` has trace `0`. -/
@[simp]
theorem trace_slPrincipalSlice (n : ℕ) (R : Type*) [Ring R] (t : Fin n → R) :
    (slPrincipalSlice n R t).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, slPrincipalSlice_apply]
  have hi : i.1 < n := i.2
  split_ifs <;> first | rfl | omega

/-- Over a commutative ring, `slPrincipalSlice n R t` equals `genericCompanionMatrix` with `t_0`
set to `0`. -/
theorem slPrincipalSlice_eq_genericCompanionMatrix (n : ℕ) (R : Type*) [CommRing R]
    (t : Fin n → R) :
    slPrincipalSlice n R t =
      genericCompanionMatrix R n (fun k ↦ if k.1 = 0 then 0 else t k) := by
  ext i j
  rw [slPrincipalSlice_apply, genericCompanionMatrix_def, Matrix.companion_apply]
  by_cases hj : j.1 + 1 < n
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    have hsum_coeff :
        (∑ k : Fin n, Polynomial.C (if k.1 = 0 then (0 : R) else t k) *
          Polynomial.X ^ (n - 1 - k.1)).coeff i.1 =
        ∑ k : Fin n, (Polynomial.C (if k.1 = 0 then (0 : R) else t k) *
          Polynomial.X ^ (n - 1 - k.1)).coeff i.1 := by
      simpa only [Polynomial.lcoeff_apply] using
        map_sum (Polynomial.lcoeff R i.1)
          (fun k : Fin n ↦ Polynomial.C (if k.1 = 0 then (0 : R) else t k) *
            Polynomial.X ^ (n - 1 - k.1)) Finset.univ
    have hi : i.1 ≠ n := Nat.ne_of_lt i.2
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hi), zero_sub, neg_neg,
      hsum_coeff, Finset.sum_eq_single ⟨n - 1 - i.1, by omega⟩]
    · simp only [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h0 hi' <;> first | rfl | omega
    · intro k _ hk
      have hk1 : k.1 ≠ n - 1 - i.1 := fun h0 ↦ hk (Fin.ext h0)
      have hk' : i.1 ≠ n - 1 - k.1 := by omega
      simp [hk']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! #### Type `B_n` (`so_{2n+1}`) and anti-diagonal symmetric bilinear form -/

/-- The `m × m` anti-diagonal symmetric bilinear form `J_{i, j} = δ_{i + j + 1, m}`. -/
def antiDiagForm (m : ℕ) (R : Type*) [Ring R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0

/-- Unfolding identity for `antiDiagForm`. -/
theorem antiDiagForm_def (m : ℕ) (R : Type*) [Ring R] :
    antiDiagForm m R = Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0 := by rfl

/-- Entrywise evaluation of `antiDiagForm`. -/
@[simp]
theorem antiDiagForm_apply (m : ℕ) (R : Type*) [Ring R] (i j : Fin m) :
    antiDiagForm m R i j = if i.1 + j.1 + 1 = m then 1 else 0 := by rfl

/-- `antiDiagForm` is symmetric. -/
@[simp]
theorem antiDiagForm_transpose (m : ℕ) (R : Type*) [Ring R] :
    (antiDiagForm m R)ᵀ = antiDiagForm m R := by
  ext i j; simp [Nat.add_comm]

/-- Left multiplication by `antiDiagForm m R` reverses the row index. -/
theorem antiDiagForm_mul_left_apply (m : ℕ) (R : Type*) [Ring R]
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (antiDiagForm m R * M) i j = M ⟨m - 1 - i.1, by omega⟩ j := by
  have hi : i.1 < m := i.2
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m - 1 - i.1, by omega⟩]
  · simp [antiDiagForm_apply, show i.1 + (m - 1 - i.1) + 1 = m by omega]
  · intro k _ hk
    have hk' : k.1 ≠ m - 1 - i.1 := fun h ↦ hk (Fin.ext h)
    simp [antiDiagForm_apply, show i.1 + k.1 + 1 ≠ m by omega]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Right multiplication of `Mᵀ` by `antiDiagForm m R` reverses the column index. -/
theorem transpose_mul_antiDiagForm_apply (m : ℕ) (R : Type*) [Ring R]
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (Mᵀ * antiDiagForm m R) i j = M ⟨m - 1 - j.1, by omega⟩ i := by
  have hj : j.1 < m := j.2
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨m - 1 - j.1, by omega⟩]
  · simp [Matrix.transpose_apply, antiDiagForm_apply, show m - 1 - j.1 + j.1 + 1 = m by omega]
  · intro k _ hk
    have hk' : k.1 ≠ m - 1 - j.1 := fun h ↦ hk (Fin.ext h)
    simp [antiDiagForm_apply, show k.1 + j.1 + 1 ≠ m by omega]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `antiDiagForm m R` squares to the identity matrix. -/
@[simp]
theorem antiDiagForm_mul_self (m : ℕ) (R : Type*) [Ring R] :
    antiDiagForm m R * antiDiagForm m R = 1 := by
  ext i j
  have hi : i.1 < m := i.2
  have hj : j.1 < m := j.2
  simp only [antiDiagForm_mul_left_apply, antiDiagForm_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The principal nilpotent element `f ∈ so_{2n+1}(R)` of type `B_n`, with `+1` on the upper `n`
subdiagonal positions and `-1` on the lower `n` subdiagonal positions. -/
def soOddPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (if j.1 < n then 1 else -1) else 0

/-- Unfolding identity for `soOddPrincipalNilpotent`. -/
theorem soOddPrincipalNilpotent_def (n : ℕ) (R : Type*) [Ring R] :
    soOddPrincipalNilpotent n R =
      Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (if j.1 < n then 1 else -1) else 0 := by rfl

/-- Entrywise evaluation of `soOddPrincipalNilpotent`. -/
@[simp]
theorem soOddPrincipalNilpotent_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin (2 * n + 1)) :
    soOddPrincipalNilpotent n R i j =
      if i.1 = j.1 + 1 then (if j.1 < n then 1 else -1) else 0 := by rfl

/-- `soOddPrincipalNilpotent n R` is skew-symmetric with respect to `antiDiagForm (2 * n + 1) R`,
and hence lies in `so_{2n+1}(R)`. -/
theorem soOddPrincipalNilpotent_skew (n : ℕ) (R : Type*) [Ring R] :
    (soOddPrincipalNilpotent n R)ᵀ * antiDiagForm (2 * n + 1) R +
      antiDiagForm (2 * n + 1) R * soOddPrincipalNilpotent n R = 0 := by
  ext i j
  rw [Matrix.add_apply, transpose_mul_antiDiagForm_apply, antiDiagForm_mul_left_apply,
    Matrix.zero_apply, soOddPrincipalNilpotent_apply, soOddPrincipalNilpotent_apply]
  split_ifs <;> simp_all <;> omega

/-- `soOddPrincipalNilpotent n R` is traceless. -/
@[simp]
theorem trace_soOddPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] :
    (soOddPrincipalNilpotent n R).trace = 0 := by
  rw [Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ by simp

private theorem soOddPrincipalNilpotent_mulVec_single_castSucc (n : ℕ) (R : Type*) [Ring R]
    (j : Fin (2 * n)) :
    soOddPrincipalNilpotent n R *ᵥ Pi.single j.castSucc 1 =
      (if j.1 < n then (1 : R) else -1) • Pi.single j.succ 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single j.castSucc (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
    soOddPrincipalNilpotent_apply, Pi.single_eq_same, mul_one, Pi.smul_apply, Pi.single_apply,
    Fin.val_castSucc, smul_eq_mul]
  by_cases hi : i = j.succ
  · subst hi; simp [Fin.val_succ]
  · have hi' : i.1 ≠ j.1 + 1 := fun h ↦ hi (Fin.ext h)
    simp [hi, hi']

private theorem soOddPrincipalNilpotent_mulVec_single_last (n : ℕ) (R : Type*) [Ring R] :
    soOddPrincipalNilpotent n R *ᵥ Pi.single (Fin.last (2 * n)) 1 = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single (Fin.last (2 * n))
      (fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero]),
    soOddPrincipalNilpotent_apply, Pi.single_eq_same, mul_one, Fin.val_last, Pi.zero_apply]
  exact ite_eq_right_iff.mpr (by omega)

private theorem soOddPrincipalNilpotent_pow_mulVec_single (n : ℕ) (R : Type*) [Ring R]
    (m : ℕ) (j : Fin (2 * n + 1)) :
    (soOddPrincipalNilpotent n R ^ m) *ᵥ Pi.single j 1 =
      if h : j.1 + m < 2 * n + 1 then
        ((List.range m).map fun r ↦ if j.1 + r < n then (1 : R) else -1).prod •
          Pi.single ⟨j.1 + m, h⟩ 1
      else 0 := by
  induction m with
  | zero => rw [pow_zero, Matrix.one_mulVec]; simp [j.2]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    by_cases hm : j.1 + m < 2 * n + 1
    · simp only [hm, ↓reduceDIte]
      by_cases hms : j.1 + (m + 1) < 2 * n + 1
      · have hm' : j.1 + m < 2 * n := by omega
        have hcast : (⟨j.1 + m, hm⟩ : Fin (2 * n + 1)) =
            (⟨j.1 + m, hm'⟩ : Fin (2 * n)).castSucc := rfl
        rw [mulVec_signChain_smul, hcast, soOddPrincipalNilpotent_mulVec_single_castSucc,
          smul_smul, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton]
        have hsucc : (⟨j.1 + m, hm'⟩ : Fin (2 * n)).succ = ⟨j.1 + (m + 1), hms⟩ := by
          ext; simp [Nat.add_assoc]
        rw [hsucc]
        simp [hms]
      · have hlast : (⟨j.1 + m, hm⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) := by
          ext; simp; omega
        rw [mulVec_signChain_smul, hlast, soOddPrincipalNilpotent_mulVec_single_last, smul_zero]
        simp [hms]
    · simp [hm, show ¬(j.1 + (m + 1) < 2 * n + 1) by omega]

/-- `soOddPrincipalNilpotent n R` is nilpotent of index `2 * n + 1`. -/
theorem soOddPrincipalNilpotent_pow_eq_zero (n : ℕ) (R : Type*) [Ring R] :
    soOddPrincipalNilpotent n R ^ (2 * n + 1) = 0 := by
  apply Matrix.ext_of_mulVec_single; intro j
  have hj : j.1 < 2 * n + 1 := j.2
  rw [soOddPrincipalNilpotent_pow_mulVec_single, Matrix.zero_mulVec]
  simp [show ¬(j.1 + (2 * n + 1) < 2 * n + 1) by omega]

/-- Over any field `K`, the pair `(soOddPrincipalNilpotent n K, 0)` admits `e_0` as a cyclic
vector in `K^{2n+1}`. -/
theorem hasCyclicVector_soOddPrincipalNilpotent_zero (n : ℕ) (K : Type*) [Field K]
    (hcomm : Commute (soOddPrincipalNilpotent n K) 0) :
    HasCyclicVector (soOddPrincipalNilpotent n K) 0 hcomm := by
  rw [hasCyclicVector_iff]
  refine ⟨Pi.single 0 1, fun w ↦ ?_⟩
  refine ⟨∑ k : Fin (2 * n + 1),
    MvPolynomial.C (w k * (signChainCoeff n K k.1)⁻¹) * planeX K ^ k.1, ?_⟩
  simp only [map_sum, map_mul, evalPairHom_C, map_pow, evalPairHom_planeX,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mulVec,
    Matrix.smul_mulVec]
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · have hpow := soOddPrincipalNilpotent_pow_mulVec_single n K i.1 0
    simp only [Fin.val_zero, zero_add, i.2, ↓reduceDIte] at hpow
    rw [hpow]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, ← mul_assoc]
    change w i * (signChainCoeff n K i.1)⁻¹ * signChainCoeff n K i.1 = w i
    rw [mul_assoc, inv_mul_cancel₀ (signChainCoeff_ne_zero n K i.1), mul_one]
  · intro k _ hki
    have hpow := soOddPrincipalNilpotent_pow_mulVec_single n K k.1 0
    simp only [Fin.val_zero, zero_add, k.2, ↓reduceDIte] at hpow
    have hne : i ≠ ⟨k.1, k.2⟩ := fun h ↦ hki (Fin.ext (congrArg Fin.val h).symm)
    rw [hpow]
    simp [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! #### Type `C_n` (`sp_{2n}`) and standard symplectic form matrix -/

/-- The standard `2n × 2n` skew-symmetric symplectic matrix `Ω = [[0, I_n], [-I_n, 0]]` over an
arbitrary ring `R`. -/
def stdSymplecticFormMatrix (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦ if i.1 + n = j.1 then 1 else if j.1 + n = i.1 then -1 else 0

/-- Unfolding identity for `stdSymplecticFormMatrix`. -/
theorem stdSymplecticFormMatrix_def (n : ℕ) (R : Type*) [Ring R] :
    stdSymplecticFormMatrix n R =
      Matrix.of fun i j ↦ if i.1 + n = j.1 then 1 else if j.1 + n = i.1 then -1 else 0 := by rfl

/-- Entrywise evaluation of `stdSymplecticFormMatrix`. -/
@[simp]
theorem stdSymplecticFormMatrix_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin (2 * n)) :
    stdSymplecticFormMatrix n R i j =
      if i.1 + n = j.1 then 1 else if j.1 + n = i.1 then -1 else 0 := by rfl

/-- `stdSymplecticFormMatrix` is skew-symmetric: `Ωᵀ = -Ω`. -/
@[simp]
theorem stdSymplecticFormMatrix_transpose (n : ℕ) (R : Type*) [Ring R] :
    (stdSymplecticFormMatrix n R)ᵀ = -stdSymplecticFormMatrix n R := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, stdSymplecticFormMatrix_apply,
    stdSymplecticFormMatrix_apply]
  by_cases h1 : i.1 + n = j.1
  · have h2 : ¬(j.1 + n = i.1) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : j.1 + n = i.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), neg_neg]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), neg_zero]

private theorem stdSymplecticFormMatrix_mul_left_apply (n : ℕ) (R : Type*) [Ring R]
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (i j : Fin (2 * n)) :
    (stdSymplecticFormMatrix n R * M) i j =
      if h : i.1 < n then M ⟨i.1 + n, by omega⟩ j else -M ⟨i.1 - n, by omega⟩ j := by
  have hi2 : i.1 < 2 * n := i.2
  rw [Matrix.mul_apply]
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.1 + n, by omega⟩]
    · simp [stdSymplecticFormMatrix_apply]
    · intro k _ hk; have hk' : k.1 ≠ i.1 + n := fun h ↦ hk (Fin.ext h)
      simp [stdSymplecticFormMatrix_apply, show i.1 + n ≠ k.1 by omega,
        show k.1 + n ≠ i.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.1 - n, by omega⟩]
    · simp [stdSymplecticFormMatrix_apply, show ¬(i.1 + n = i.1 - n) by omega,
        show i.1 - n + n = i.1 by omega]
    · intro k _ hk; have hk' : k.1 ≠ i.1 - n := fun h ↦ hk (Fin.ext h)
      simp [stdSymplecticFormMatrix_apply, show i.1 + n ≠ k.1 by omega,
        show k.1 + n ≠ i.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem transpose_mul_stdSymplecticFormMatrix_apply (n : ℕ) (R : Type*) [Ring R]
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (i j : Fin (2 * n)) :
    (Mᵀ * stdSymplecticFormMatrix n R) i j =
      if h : j.1 < n then -M ⟨j.1 + n, by omega⟩ i else M ⟨j.1 - n, by omega⟩ i := by
  have hj2 : j.1 < 2 * n := j.2
  rw [Matrix.mul_apply]
  by_cases hj : j.1 < n
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j.1 + n, by omega⟩]
    · simp [Matrix.transpose_apply, stdSymplecticFormMatrix_apply,
        show ¬(j.1 + n + n = j.1) by omega]
    · intro k _ hk; have hk' : k.1 ≠ j.1 + n := fun h ↦ hk (Fin.ext h)
      simp [stdSymplecticFormMatrix_apply, show k.1 + n ≠ j.1 by omega,
        show j.1 + n ≠ k.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j.1 - n, by omega⟩]
    · simp [Matrix.transpose_apply, stdSymplecticFormMatrix_apply,
        show j.1 - n + n = j.1 by omega]
    · intro k _ hk; have hk' : k.1 ≠ j.1 - n := fun h ↦ hk (Fin.ext h)
      simp [stdSymplecticFormMatrix_apply, show k.1 + n ≠ j.1 by omega,
        show j.1 + n ≠ k.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem stdSymplecticFormMatrix_mulVec_apply (n : ℕ) (R : Type*) [Ring R]
    (v : Fin (2 * n) → R) (i : Fin (2 * n)) :
    (stdSymplecticFormMatrix n R *ᵥ v) i =
      if h : i.1 < n then v ⟨i.1 + n, by omega⟩ else -v ⟨i.1 - n, by omega⟩ := by
  have hi2 : i.1 < 2 * n := i.2
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.1 + n, by omega⟩]
    · simp [stdSymplecticFormMatrix_apply]
    · intro k _ hk; have hk' : k.1 ≠ i.1 + n := fun h ↦ hk (Fin.ext h)
      simp [stdSymplecticFormMatrix_apply, show i.1 + n ≠ k.1 by omega,
        show k.1 + n ≠ i.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.1 - n, by omega⟩]
    · simp [stdSymplecticFormMatrix_apply, show ¬(i.1 + n = i.1 - n) by omega,
        show i.1 - n + n = i.1 by omega]
    · intro k _ hk; have hk' : k.1 ≠ i.1 - n := fun h ↦ hk (Fin.ext h)
      simp [stdSymplecticFormMatrix_apply, show i.1 + n ≠ k.1 by omega,
        show k.1 + n ≠ i.1 by omega]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `stdSymplecticFormMatrix` satisfies `Ω ^ 2 = -1`. -/
theorem stdSymplecticFormMatrix_mul_self (n : ℕ) (R : Type*) [Ring R] :
    stdSymplecticFormMatrix n R * stdSymplecticFormMatrix n R = -1 := by
  ext i j
  have hi2 : i.1 < 2 * n := i.2
  have hj2 : j.1 < 2 * n := j.2
  rw [stdSymplecticFormMatrix_mul_left_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    by_cases hi : i.1 < n
    · simp [hi, stdSymplecticFormMatrix_apply, show i.1 + n + n ≠ i.1 by omega]
    · simp [hi, stdSymplecticFormMatrix_apply, show i.1 - n + n = i.1 by omega]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), neg_zero]
    have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    by_cases hi : i.1 < n
    · simp [hi, stdSymplecticFormMatrix_apply, show i.1 + n + n ≠ j.1 by omega,
        show j.1 ≠ i.1 by omega]
    · simp [hi, stdSymplecticFormMatrix_apply, show i.1 - n + n ≠ j.1 by omega,
        show j.1 + n ≠ i.1 - n by omega]

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `AlgebraicGeometry.stdSymplecticFormMatrix`, retained for downstream
callers alongside `SiegelGeometry.stdSymplecticForm` (the corresponding real bilinear form on
`(Fin n → ℝ) × (Fin n → ℝ)`). -/
abbrev stdSymplecticForm (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  stdSymplecticFormMatrix n R

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Unfolding identity for `stdSymplecticForm`. -/
theorem stdSymplecticForm_def (n : ℕ) (R : Type*) [Ring R] :
    stdSymplecticForm n R =
      Matrix.of fun i j ↦ if i.1 + n = j.1 then 1 else if j.1 + n = i.1 then -1 else 0 :=
  stdSymplecticFormMatrix_def n R

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Entrywise evaluation of `stdSymplecticForm`. -/
theorem stdSymplecticForm_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin (2 * n)) :
    stdSymplecticForm n R i j =
      if i.1 + n = j.1 then 1 else if j.1 + n = i.1 then -1 else 0 :=
  stdSymplecticFormMatrix_apply n R i j

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- `stdSymplecticForm` is skew-symmetric: `Ωᵀ = -Ω`. -/
theorem stdSymplecticForm_transpose (n : ℕ) (R : Type*) [Ring R] :
    (stdSymplecticForm n R)ᵀ = -stdSymplecticForm n R :=
  stdSymplecticFormMatrix_transpose n R

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- `stdSymplecticForm` satisfies `Ω ^ 2 = -1`. -/
theorem stdSymplecticForm_mul_self (n : ℕ) (R : Type*) [Ring R] :
    stdSymplecticForm n R * stdSymplecticForm n R = -1 :=
  stdSymplecticFormMatrix_mul_self n R

/-- Over `ℝ`, evaluating the bilinear form `u ⬝ᵥ (stdSymplecticFormMatrix n ℝ *ᵥ v)` on
block-concatenated vectors `(p.1, p.2)` and `(q.1, q.2)` in `Fin (2 * n) → ℝ` recovers
`SiegelGeometry.stdSymplecticForm n p q`. -/
theorem dotProduct_stdSymplecticFormMatrix_mulVec_eq_siegel (n : ℕ)
    (p q : (Fin n → ℝ) × (Fin n → ℝ)) :
    dotProduct
      (fun k : Fin (2 * n) ↦ if h : k.1 < n then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - n, by omega⟩)
      (stdSymplecticFormMatrix n ℝ *ᵥ
        fun k : Fin (2 * n) ↦ if h : k.1 < n then q.1 ⟨k.1, h⟩ else q.2 ⟨k.1 - n, by omega⟩) =
      SiegelGeometry.stdSymplecticForm n p q := by
  rw [dotProduct, SiegelGeometry.stdSymplecticForm_apply]
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinl : (e (Sum.inl i)).1 = i.1 := by
    simp [e, finSumFinEquiv_apply_left]
  have hinr : (e (Sum.inr i)).1 = i.1 + n := by
    simp [e, finSumFinEquiv_apply_right, Nat.add_comm]
  rw [stdSymplecticFormMatrix_mulVec_apply, stdSymplecticFormMatrix_mulVec_apply]
  have hnot : ¬(i.1 + n < n) := by omega
  simp only [hinl, hinr, i.2, hnot, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  ring

/-- The principal nilpotent element `f ∈ sp_{2n}(R)` of type `C_n`, given in `n × n` blocks by
`[[J_n, 0], [E_{n-1, n-1}, -J_nᵀ]]`. -/
def spPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j ↦
    if j.1 + 1 < n ∧ i.1 = j.1 + 1 then 1
    else if i.1 = 2 * n - 1 ∧ j.1 = n - 1 ∧ 0 < n then 1
    else if n ≤ i.1 ∧ i.1 + 1 < 2 * n ∧ j.1 = i.1 + 1 then -1
    else 0

/-- Unfolding identity for `spPrincipalNilpotent`. -/
theorem spPrincipalNilpotent_def (n : ℕ) (R : Type*) [Ring R] :
    spPrincipalNilpotent n R = Matrix.of fun i j ↦
      if j.1 + 1 < n ∧ i.1 = j.1 + 1 then 1
      else if i.1 = 2 * n - 1 ∧ j.1 = n - 1 ∧ 0 < n then 1
      else if n ≤ i.1 ∧ i.1 + 1 < 2 * n ∧ j.1 = i.1 + 1 then -1
      else 0 := by rfl

/-- Entrywise evaluation of `spPrincipalNilpotent`. -/
@[simp]
theorem spPrincipalNilpotent_apply (n : ℕ) (R : Type*) [Ring R] (i j : Fin (2 * n)) :
    spPrincipalNilpotent n R i j =
      if j.1 + 1 < n ∧ i.1 = j.1 + 1 then 1
      else if i.1 = 2 * n - 1 ∧ j.1 = n - 1 ∧ 0 < n then 1
      else if n ≤ i.1 ∧ i.1 + 1 < 2 * n ∧ j.1 = i.1 + 1 then -1
      else 0 := by rfl

private theorem spPrincipalNilpotent_apply_of_lt_of_lt {n : ℕ} {R : Type*} [Ring R]
    (a b : ℕ) (ha : a < n) (hb : b < n) :
    spPrincipalNilpotent n R ⟨a, by omega⟩ ⟨b, by omega⟩ =
      if b + 1 < n ∧ a = b + 1 then 1 else 0 := by
  simp only [spPrincipalNilpotent_apply]
  split_ifs <;> first | rfl | omega

private theorem spPrincipalNilpotent_apply_of_ge_of_lt {n : ℕ} {R : Type*} [Ring R]
    (a b : ℕ) (ha1 : n ≤ a) (ha2 : a < 2 * n) (hb : b < n) :
    spPrincipalNilpotent n R ⟨a, ha2⟩ ⟨b, by omega⟩ =
      if a = 2 * n - 1 ∧ b = n - 1 then 1 else 0 := by
  simp only [spPrincipalNilpotent_apply]
  split_ifs <;> first | rfl | omega

private theorem spPrincipalNilpotent_apply_of_lt_of_ge {n : ℕ} {R : Type*} [Ring R]
    (a b : ℕ) (ha : a < n) (hb1 : n ≤ b) (hb2 : b < 2 * n) :
    spPrincipalNilpotent n R ⟨a, by omega⟩ ⟨b, hb2⟩ = 0 := by
  simp only [spPrincipalNilpotent_apply]
  split_ifs <;> first | rfl | omega

private theorem spPrincipalNilpotent_apply_of_ge_of_ge {n : ℕ} {R : Type*} [Ring R]
    (a b : ℕ) (ha1 : n ≤ a) (ha2 : a < 2 * n) (hb1 : n ≤ b) (hb2 : b < 2 * n) :
    spPrincipalNilpotent n R ⟨a, ha2⟩ ⟨b, hb2⟩ =
      if a + 1 < 2 * n ∧ b = a + 1 then -1 else 0 := by
  simp only [spPrincipalNilpotent_apply]
  split_ifs <;> first | rfl | omega

/-- `spPrincipalNilpotent n R` is skew-symmetric with respect to `stdSymplecticFormMatrix n R`,
and hence lies in `sp_{2n}(R)`. -/
theorem spPrincipalNilpotent_skew (n : ℕ) (R : Type*) [Ring R] :
    (spPrincipalNilpotent n R)ᵀ * stdSymplecticFormMatrix n R +
      stdSymplecticFormMatrix n R * spPrincipalNilpotent n R = 0 := by
  ext i j
  have hi2 : i.1 < 2 * n := i.2
  have hj2 : j.1 < 2 * n := j.2
  rw [Matrix.add_apply, transpose_mul_stdSymplecticFormMatrix_apply,
    stdSymplecticFormMatrix_mul_left_apply, Matrix.zero_apply]
  by_cases hj : j.1 < n <;> by_cases hi : i.1 < n
  · simp only [hj, hi, ↓reduceDIte,
      spPrincipalNilpotent_apply_of_ge_of_lt (j.1 + n) i.1 (by omega) (by omega) hi,
      spPrincipalNilpotent_apply_of_ge_of_lt (i.1 + n) j.1 (by omega) (by omega) hj]
    by_cases h1 : j.1 + n = 2 * n - 1 ∧ i.1 = n - 1
    · have h2 : i.1 + n = 2 * n - 1 ∧ j.1 = n - 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), neg_add_cancel]
    · have h2 : ¬(i.1 + n = 2 * n - 1 ∧ j.1 = n - 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), neg_zero, add_zero]
  · simp only [hj, hi, ↓reduceDIte,
      spPrincipalNilpotent_apply_of_ge_of_ge (j.1 + n) i.1 (by omega) (by omega) (by omega) hi2,
      spPrincipalNilpotent_apply_of_lt_of_lt (i.1 - n) j.1 (by omega) hj]
    by_cases h1 : j.1 + n + 1 < 2 * n ∧ i.1 = j.1 + n + 1
    · have h2 : j.1 + 1 < n ∧ i.1 - n = j.1 + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), neg_neg, add_neg_cancel]
    · have h2 : ¬(j.1 + 1 < n ∧ i.1 - n = j.1 + 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), neg_zero, add_zero]
  · simp only [hj, hi, ↓reduceDIte,
      spPrincipalNilpotent_apply_of_lt_of_lt (j.1 - n) i.1 (by omega) hi,
      spPrincipalNilpotent_apply_of_ge_of_ge (i.1 + n) j.1 (by omega) (by omega) (by omega) hj2]
    by_cases h1 : i.1 + 1 < n ∧ j.1 - n = i.1 + 1
    · have h2 : i.1 + n + 1 < 2 * n ∧ j.1 = i.1 + n + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), add_neg_cancel]
    · have h2 : ¬(i.1 + n + 1 < 2 * n ∧ j.1 = i.1 + n + 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero]
  · simp only [hj, hi, ↓reduceDIte,
      spPrincipalNilpotent_apply_of_lt_of_ge (j.1 - n) i.1 (by omega) (by omega) hi2,
      spPrincipalNilpotent_apply_of_lt_of_ge (i.1 - n) j.1 (by omega) (by omega) hj2,
      neg_zero, add_zero]

/-- `spPrincipalNilpotent n R` is traceless. -/
@[simp]
theorem trace_spPrincipalNilpotent (n : ℕ) (R : Type*) [Ring R] :
    (spPrincipalNilpotent n R).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Matrix.diag_apply, spPrincipalNilpotent_apply]
  split_ifs <;> first | rfl | omega

private def spChainFin (n : ℕ) (k : ℕ) (hk : k < 2 * n) : Fin (2 * n) :=
  if h : k < n then ⟨k, hk⟩ else ⟨3 * n - 1 - k, by omega⟩

private theorem spChainFin_val (n k : ℕ) (hk : k < 2 * n) :
    (spChainFin n k hk).1 = if k < n then k else 3 * n - 1 - k := by
  dsimp [spChainFin]; split_ifs <;> rfl

private def spInvChainIndex (n : ℕ) (j : Fin (2 * n)) : ℕ :=
  if j.1 < n then j.1 else 3 * n - 1 - j.1

private theorem spInvChainIndex_lt (n : ℕ) (j : Fin (2 * n)) :
    spInvChainIndex n j < 2 * n := by
  have hj : j.1 < 2 * n := j.2
  dsimp [spInvChainIndex]; split_ifs <;> omega

private theorem spChainFin_spInvChainIndex (n : ℕ) (j : Fin (2 * n)) :
    spChainFin n (spInvChainIndex n j) (spInvChainIndex_lt n j) = j := by
  ext
  have hj : j.1 < 2 * n := j.2
  rw [spChainFin_val]
  dsimp [spInvChainIndex]
  split_ifs <;> omega

private theorem spChainFin_injective {n k₁ k₂ : ℕ} (hk₁ : k₁ < 2 * n) (hk₂ : k₂ < 2 * n)
    (h : spChainFin n k₁ hk₁ = spChainFin n k₂ hk₂) : k₁ = k₂ := by
  have hv := congrArg Fin.val h
  rw [spChainFin_val, spChainFin_val] at hv
  split_ifs at hv <;> omega

private theorem spPrincipalNilpotent_mulVec_spChainFin (n : ℕ) (R : Type*) [Ring R]
    (k : ℕ) (hk : k < 2 * n) :
    spPrincipalNilpotent n R *ᵥ Pi.single (spChainFin n k hk) 1 =
      if h : k + 1 < 2 * n then
        (if k < n then (1 : R) else -1) • Pi.single (spChainFin n (k + 1) h) 1
      else 0 := by
  ext i
  have hi : i.1 < 2 * n := i.2
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single (spChainFin n k hk)
      (fun r hr ↦ by rw [Pi.single_eq_of_ne hr, mul_zero]),
    Pi.single_eq_same, mul_one]
  by_cases hk1 : k < n <;> by_cases hi1 : i.1 < n
  · have hcf : spChainFin n k hk = ⟨k, hk⟩ := by
      ext; rw [spChainFin_val, ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
    rw [hcf, spPrincipalNilpotent_apply_of_lt_of_lt i.1 k hi1 hk1]
    by_cases hk2 : k + 1 < 2 * n
    · simp only [hk2, ↓reduceDIte, hk1, ↓reduceIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases h1 : k + 1 < n ∧ i.1 = k + 1
      · have heq : i = spChainFin n (k + 1) hk2 := by
          ext; rw [spChainFin_val, ite_eq_left_iff.mpr (fun h ↦ absurd h1.1 h)]; exact h1.2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_one]
      · have hne : i ≠ spChainFin n (k + 1) hk2 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [spChainFin_val] at hv
          split_ifs at hv <;> omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · simp only [hk2, ↓reduceDIte, Pi.zero_apply]
      exact ite_eq_right_iff.mpr (by omega)
  · have hcf : spChainFin n k hk = ⟨k, hk⟩ := by
      ext; rw [spChainFin_val, ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h)]
    rw [hcf, spPrincipalNilpotent_apply_of_ge_of_lt i.1 k (by omega) hi hk1]
    by_cases hk2 : k + 1 < 2 * n
    · simp only [hk2, ↓reduceDIte, hk1, ↓reduceIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases h1 : i.1 = 2 * n - 1 ∧ k = n - 1
      · have heq : i = spChainFin n (k + 1) hk2 := by
          ext; rw [spChainFin_val, ite_eq_right_iff.mpr (by omega)]; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_one]
      · have hne : i ≠ spChainFin n (k + 1) hk2 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [spChainFin_val] at hv
          split_ifs at hv <;> omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · simp only [hk2, ↓reduceDIte, Pi.zero_apply]
      exact ite_eq_right_iff.mpr (by omega)
  · have hcf : spChainFin n k hk = ⟨3 * n - 1 - k, by omega⟩ := by
      ext; rw [spChainFin_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
    rw [hcf, spPrincipalNilpotent_apply_of_lt_of_ge i.1 (3 * n - 1 - k) hi1 (by omega) (by omega)]
    by_cases hk2 : k + 1 < 2 * n
    · simp only [hk2, ↓reduceDIte, hk1, ↓reduceIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      have hne : i ≠ spChainFin n (k + 1) hk2 := by
        intro heq
        have hv := congrArg Fin.val heq
        rw [spChainFin_val] at hv
        split_ifs at hv <;> omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · simp only [hk2, ↓reduceDIte, Pi.zero_apply]
  · have hcf : spChainFin n k hk = ⟨3 * n - 1 - k, by omega⟩ := by
      ext; rw [spChainFin_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
    rw [hcf, spPrincipalNilpotent_apply_of_ge_of_ge i.1 (3 * n - 1 - k) (by omega) hi (by omega)
      (by omega)]
    by_cases hk2 : k + 1 < 2 * n
    · simp only [hk2, ↓reduceDIte, hk1, ↓reduceIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases h1 : i.1 + 1 < 2 * n ∧ 3 * n - 1 - k = i.1 + 1
      · have heq : i = spChainFin n (k + 1) hk2 := by
          ext; rw [spChainFin_val, ite_eq_right_iff.mpr (by omega)]; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_one]
      · have hne : i ≠ spChainFin n (k + 1) hk2 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [spChainFin_val] at hv
          split_ifs at hv <;> omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · simp only [hk2, ↓reduceDIte, Pi.zero_apply]
      exact ite_eq_right_iff.mpr (by omega)

private theorem spPrincipalNilpotent_pow_mulVec_spChainFin (n : ℕ) (R : Type*) [Ring R]
    (m k : ℕ) (hk : k < 2 * n) :
    (spPrincipalNilpotent n R ^ m) *ᵥ Pi.single (spChainFin n k hk) 1 =
      if h : k + m < 2 * n then
        ((List.range m).map fun r ↦ if k + r < n then (1 : R) else -1).prod •
          Pi.single (spChainFin n (k + m) h) 1
      else 0 := by
  induction m with
  | zero => rw [pow_zero, Matrix.one_mulVec]; simp [hk]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    by_cases hm : k + m < 2 * n
    · simp only [hm, ↓reduceDIte]
      by_cases hms : k + (m + 1) < 2 * n
      · rw [mulVec_signChain_smul, spPrincipalNilpotent_mulVec_spChainFin]
        simp only [hms, ↓reduceDIte, smul_smul, List.range_succ, List.map_append,
          List.prod_append, List.map_singleton, List.prod_singleton, Nat.add_assoc]
      · have hms' : ¬(k + m + 1 < 2 * n) := by omega
        rw [mulVec_signChain_smul, spPrincipalNilpotent_mulVec_spChainFin]
        simp only [hms', hms, ↓reduceDIte, smul_zero]
    · simp [hm, show ¬(k + (m + 1) < 2 * n) by omega]

/-- `spPrincipalNilpotent n R` is nilpotent of index `2 * n`. -/
theorem spPrincipalNilpotent_pow_eq_zero (n : ℕ) (R : Type*) [Ring R] :
    spPrincipalNilpotent n R ^ (2 * n) = 0 := by
  apply Matrix.ext_of_mulVec_single; intro j
  have hj : j.1 < 2 * n := j.2
  have hlt := spInvChainIndex_lt n j
  rw [← spChainFin_spInvChainIndex n j, spPrincipalNilpotent_pow_mulVec_spChainFin,
    Matrix.zero_mulVec]
  simp [show ¬(spInvChainIndex n j + 2 * n < 2 * n) by omega]

/-- Over any field `K`, the pair `(spPrincipalNilpotent n K, 0)` admits `e_0` as a cyclic vector
in `K^{2n}`. -/
theorem hasCyclicVector_spPrincipalNilpotent_zero (n : ℕ) (K : Type*) [Field K]
    (hcomm : Commute (spPrincipalNilpotent n K) 0) :
    HasCyclicVector (spPrincipalNilpotent n K) 0 hcomm := by
  rw [hasCyclicVector_iff]
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, fun w ↦ ⟨0, ?_⟩⟩; ext i; exact Fin.elim0 i
  · refine ⟨Pi.single ⟨0, by omega⟩ 1, fun w ↦ ?_⟩
    have h0 : spChainFin n 0 (by omega) = ⟨0, by omega⟩ := by
      ext; simp [spChainFin, Nat.pos_of_ne_zero hn]
    refine ⟨∑ k : Fin (2 * n),
      MvPolynomial.C (w (spChainFin n k.1 k.2) * (signChainCoeff n K k.1)⁻¹) *
        planeX K ^ k.1, ?_⟩
    simp only [map_sum, map_mul, evalPairHom_C, map_pow, evalPairHom_planeX,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.sum_mulVec,
      Matrix.smul_mulVec]
    ext i
    have hi : i.1 < 2 * n := i.2
    have hlt : spInvChainIndex n i < 2 * n := spInvChainIndex_lt n i
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨spInvChainIndex n i, hlt⟩]
    · have hpow :=
        spPrincipalNilpotent_pow_mulVec_spChainFin n K (spInvChainIndex n i) 0 (by omega)
      simp only [zero_add, h0, hlt, ↓reduceDIte] at hpow
      rw [hpow]
      simp only [Pi.smul_apply, smul_eq_mul, spChainFin_spInvChainIndex,
        Pi.single_eq_same, mul_one, ← mul_assoc]
      change w i * (signChainCoeff n K (spInvChainIndex n i))⁻¹ *
        signChainCoeff n K (spInvChainIndex n i) = w i
      rw [mul_assoc, inv_mul_cancel₀ (signChainCoeff_ne_zero n K _), mul_one]
    · intro k _ hk
      have hk2 : k.1 < 2 * n := k.2
      have hpow := spPrincipalNilpotent_pow_mulVec_spChainFin n K k.1 0 (by omega)
      simp only [zero_add, h0, k.2, ↓reduceDIte] at hpow
      have hne : i ≠ spChainFin n k.1 k.2 := by
        intro heq; apply hk; ext
        rw [← spChainFin_spInvChainIndex n i] at heq
        exact (spChainFin_injective (spInvChainIndex_lt n i) k.2 heq).symm
      rw [hpow]
      simp [Pi.smul_apply, smul_eq_mul, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

end ClassicalNormalForms

/-! ### Section 2: Non-cyclic regular zero-fiber witness in `sl_3` -/

section Sl3Witness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- First matrix `E_{0, 1}` in the non-cyclic regular zero-fiber pair witness in `sl_3`. -/
def sl3NonCyclicWitnessA (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R := Matrix.single 0 1 1

/-- Second matrix `E_{0, 2}` in the non-cyclic regular zero-fiber pair witness in `sl_3`. -/
def sl3NonCyclicWitnessB (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R := Matrix.single 0 2 1

/-- Unfolding identity for `sl3NonCyclicWitnessA`. -/
theorem sl3NonCyclicWitnessA_def (R : Type*) [Ring R] :
    sl3NonCyclicWitnessA R = Matrix.single 0 1 1 := by rfl

/-- Unfolding identity for `sl3NonCyclicWitnessB`. -/
theorem sl3NonCyclicWitnessB_def (R : Type*) [Ring R] :
    sl3NonCyclicWitnessB R = Matrix.single 0 2 1 := by rfl

/-- Entrywise evaluation of `sl3NonCyclicWitnessA`. -/
@[simp]
theorem sl3NonCyclicWitnessA_apply (R : Type*) [Ring R] (i j : Fin 3) :
    sl3NonCyclicWitnessA R i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  simp [sl3NonCyclicWitnessA_def, Matrix.single, eq_comm]

/-- Entrywise evaluation of `sl3NonCyclicWitnessB`. -/
@[simp]
theorem sl3NonCyclicWitnessB_apply (R : Type*) [Ring R] (i j : Fin 3) :
    sl3NonCyclicWitnessB R i j = if i = 0 ∧ j = 2 then 1 else 0 := by
  simp [sl3NonCyclicWitnessB_def, Matrix.single, eq_comm]

/-- `sl3NonCyclicWitnessA R` is traceless. -/
@[simp]
theorem trace_sl3NonCyclicWitnessA (R : Type*) [Ring R] :
    (sl3NonCyclicWitnessA R).trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_three]; simp [sl3NonCyclicWitnessA, Matrix.single]

/-- `sl3NonCyclicWitnessB R` is traceless. -/
@[simp]
theorem trace_sl3NonCyclicWitnessB (R : Type*) [Ring R] :
    (sl3NonCyclicWitnessB R).trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_three]; simp [sl3NonCyclicWitnessB, Matrix.single]

private theorem sl3NonCyclicWitnessA_sq (R : Type*) [Ring R] :
    sl3NonCyclicWitnessA R ^ 2 = 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3NonCyclicWitnessA, Matrix.mul_apply, Matrix.single]

private theorem sl3NonCyclicWitnessB_sq (R : Type*) [Ring R] :
    sl3NonCyclicWitnessB R ^ 2 = 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single]

private theorem sl3NonCyclicWitnessA_mul_B (R : Type*) [Ring R] :
    sl3NonCyclicWitnessA R * sl3NonCyclicWitnessB R = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3NonCyclicWitnessA, sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single]

private theorem sl3NonCyclicWitnessB_mul_A (R : Type*) [Ring R] :
    sl3NonCyclicWitnessB R * sl3NonCyclicWitnessA R = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3NonCyclicWitnessA, sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single]

private theorem mem_commonCentralizer_sl3_witness_iff {K : Type*} [Field K]
    (C : Matrix (Fin 3) (Fin 3) K) :
    C ∈ commonCentralizer K (sl3NonCyclicWitnessA K) (sl3NonCyclicWitnessB K) ↔
      C 1 0 = 0 ∧ C 2 0 = 0 ∧ C 1 2 = 0 ∧ C 2 1 = 0 ∧ C 1 1 = C 0 0 ∧ C 2 2 = C 0 0 := by
  rw [mem_commonCentralizer_iff, LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket]
  constructor
  · rintro ⟨hA, hB⟩
    have hA' := fun i j ↦ congrFun (congrFun hA i) j
    have hB' := fun i j ↦ congrFun (congrFun hB i) j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sl3NonCyclicWitnessA, Matrix.mul_apply, Matrix.single] using hA' 0 0
    · simpa [sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single] using hB' 0 0
    · simpa [sl3NonCyclicWitnessA, Matrix.mul_apply, Matrix.single] using hA' 0 2
    · simpa [sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single] using hB' 0 1
    · simpa [sl3NonCyclicWitnessA, Matrix.mul_apply, Matrix.single, sub_eq_zero] using hA' 0 1
    · simpa [sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single, sub_eq_zero] using hB' 0 2
  · rintro ⟨h10, h20, h12, h21, h11, h22⟩
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl3NonCyclicWitnessA, Matrix.mul_apply, Matrix.single, h10, h20, h12, h11]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single, h10, h20, h21, h22]

private def sl3CentralizerEquiv (K : Type*) [Field K] [CharZero K] :
    commonCentralizer K
      (⟨sl3NonCyclicWitnessA K, LieAlgebra.SpecialLinear.mem_sl_iff.mpr
        (trace_sl3NonCyclicWitnessA K)⟩ : LieAlgebra.SpecialLinear.sl (Fin 3) K)
      ⟨sl3NonCyclicWitnessB K, LieAlgebra.SpecialLinear.mem_sl_iff.mpr
        (trace_sl3NonCyclicWitnessB K)⟩ ≃ₗ[K] (Fin 2 → K) where
  toFun C := ![C.1.1 0 1, C.1.1 0 2]
  invFun v :=
    ⟨⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then v 0 else if i = 0 ∧ j = 2 then v 1 else 0,
      LieAlgebra.SpecialLinear.mem_sl_iff.mpr (by simp [Matrix.trace, Fin.sum_univ_three])⟩,
    by
      rw [mem_commonCentralizer_iff]; constructor
      · apply Subtype.ext; change ⁅sl3NonCyclicWitnessA K, _⁆ = 0
        rw [LieRing.of_associative_ring_bracket]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl3NonCyclicWitnessA, Matrix.mul_apply, Matrix.single]
      · apply Subtype.ext; change ⁅sl3NonCyclicWitnessB K, _⁆ = 0
        rw [LieRing.of_associative_ring_bracket]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [sl3NonCyclicWitnessB, Matrix.mul_apply, Matrix.single]⟩
  left_inv C := by
    have hC2 := (mem_commonCentralizer_iff K _ _ C.1).mp C.2
    have hmem : C.1.1 ∈ commonCentralizer K (sl3NonCyclicWitnessA K) (sl3NonCyclicWitnessB K) :=
      (mem_commonCentralizer_iff K _ _ C.1.1).mpr
        ⟨congrArg Subtype.val hC2.1, congrArg Subtype.val hC2.2⟩
    rcases (mem_commonCentralizer_sl3_witness_iff C.1.1).mp hmem with
      ⟨h10, h20, h12, h21, h11, h22⟩
    have htr : C.1.1.trace = 0 := LieAlgebra.SpecialLinear.mem_sl_iff.mp C.1.2
    rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply, Matrix.diag_apply,
      h11, h22] at htr
    have h00 : C.1.1 0 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination htr : (3 : K) * C.1.1 0 0 = 0)).resolve_left
        (by norm_num)
    apply Subtype.ext; apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h20, h12, h21, h11, h22]
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' C₁ C₂ := by ext i; fin_cases i <;> simp
  map_smul' r C := by ext i; fin_cases i <;> simp

private theorem evalPairHom_sl3_witness_tail {K : Type*} [Field K]
    (hcomm : Commute (sl3NonCyclicWitnessA K) (sl3NonCyclicWitnessB K))
    (P : PlanePoly K) (v : Fin 3 → K) :
    ((evalPairHom (sl3NonCyclicWitnessA K) (sl3NonCyclicWitnessB K) hcomm P).mulVec v) 1 =
      P.coeff 0 * v 1 ∧
    ((evalPairHom (sl3NonCyclicWitnessA K) (sl3NonCyclicWitnessB K) hcomm P).mulVec v) 2 =
      P.coeff 0 * v 2 := by
  induction P using MvPolynomial.induction_on' with
  | monomial f a =>
    rw [evalPairHom_monomial, Matrix.smul_mulVec]
    rcases hk0 : f 0 with _ | _ | k0
    · rcases hk1 : f 1 with _ | _ | k1
      · have hf0 : f = 0 := by ext j; fin_cases j <;> simp_all
        subst hf0; simp [Matrix.one_mulVec]
      · have hfne : f ≠ 0 := by intro h; subst h; simp at hk1
        simp [hfne, sl3NonCyclicWitnessB, Matrix.mulVec, dotProduct, Matrix.single]
      · have hfne : f ≠ 0 := by intro h; subst h; simp at hk1
        have hpow : sl3NonCyclicWitnessB K ^ (k1 + 2) = 0 := by
          rw [pow_add, sl3NonCyclicWitnessB_sq, Matrix.mul_zero]
        simp [hfne, hpow]
    · have hfne : f ≠ 0 := by intro h; subst h; simp at hk0
      rcases f 1 with _ | k1
      · simp [hfne, sl3NonCyclicWitnessA, Matrix.mulVec, dotProduct, Matrix.single]
      · have hmul : sl3NonCyclicWitnessA K * sl3NonCyclicWitnessB K ^ (k1 + 1) = 0 := by
          rw [pow_succ', ← Matrix.mul_assoc, sl3NonCyclicWitnessA_mul_B, Matrix.zero_mul]
        simp [hfne, hmul]
    · have hfne : f ≠ 0 := by intro h; subst h; simp at hk0
      have hpow : sl3NonCyclicWitnessA K ^ (k0 + 2) = 0 := by
        rw [pow_add, sl3NonCyclicWitnessA_sq, Matrix.mul_zero]
      simp [hfne, hpow]
  | add P Q ihP ihQ =>
    simp only [map_add, Matrix.add_mulVec, Pi.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, add_mul]
    exact ⟨by rw [ihP.1, ihQ.1], by rw [ihP.2, ihQ.2]⟩

private theorem isAdNilpotent_sl3_of_sq_eq_zero {K : Type*} [Field K]
    (A : LieAlgebra.SpecialLinear.sl (Fin 3) K) (hsq : (A.1 : Matrix (Fin 3) (Fin 3) K) ^ 2 = 0) :
    IsNilpotent (ad K (LieAlgebra.SpecialLinear.sl (Fin 3) K) A) := by
  obtain ⟨m, hm⟩ := isNilpotent_ad_of_pow_eq_zero (R := K) hsq
  refine ⟨m, LinearMap.ext fun C ↦ Subtype.ext ?_⟩
  have hC : ((ad K (Matrix (Fin 3) (Fin 3) K) A.1) ^ m) C.1 = 0 := by rw [hm]; rfl
  have had_pow : ∀ k : ℕ, ((ad K (LieAlgebra.SpecialLinear.sl (Fin 3) K) A ^ k) C).1 =
      (ad K (Matrix (Fin 3) (Fin 3) K) A.1 ^ k) C.1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change ⁅A.1, ((ad K (LieAlgebra.SpecialLinear.sl (Fin 3) K) A ^ k) C).1⁆ = _
      rw [ih]; rfl
  rw [had_pow m]; exact hC

/-- Positive and negative witness in `sl_3(K)`: the pair `(E_{0, 1}, E_{0, 2})` lies in
`Hilb_0(sl_3) \ Hilb^{reg}(sl_3)`, satisfying `IsRegularCommutingPairZeroFiber K 2` (regular
commuting nilpotent pair of rank `2`, though neither coordinate is regular in `sl_3`) while
admitting no cyclic vector in `K^3`. -/
theorem exists_regular_zeroFiber_nonCyclic_sl3 (K : Type*) [Field K] [CharZero K] :
    ∃ A B : LieAlgebra.SpecialLinear.sl (Fin 3) K,
      IsRegularCommutingPairZeroFiber K 2 (A, B) ∧
      ∀ hcomm : Commute (A : Matrix (Fin 3) (Fin 3) K) (B : Matrix (Fin 3) (Fin 3) K),
        ¬ HasCyclicVector (A : Matrix (Fin 3) (Fin 3) K)
            (B : Matrix (Fin 3) (Fin 3) K) hcomm := by
  let A : LieAlgebra.SpecialLinear.sl (Fin 3) K :=
    ⟨sl3NonCyclicWitnessA K, LieAlgebra.SpecialLinear.mem_sl_iff.mpr (trace_sl3NonCyclicWitnessA K)⟩
  let B : LieAlgebra.SpecialLinear.sl (Fin 3) K :=
    ⟨sl3NonCyclicWitnessB K, LieAlgebra.SpecialLinear.mem_sl_iff.mpr (trace_sl3NonCyclicWitnessB K)⟩
  have hcomm : IsCommutingPair (A, B) := by
    rw [isCommutingPair_iff]; apply Subtype.ext
    change ⁅sl3NonCyclicWitnessA K, sl3NonCyclicWitnessB K⁆ = 0
    rw [LieRing.of_associative_ring_bracket, sl3NonCyclicWitnessA_mul_B,
      sl3NonCyclicWitnessB_mul_A, sub_self]
  have hdim : Module.finrank K (commonCentralizer K A B) = 2 := by
    rw [(sl3CentralizerEquiv K).finrank_eq, Module.finrank_fin_fun]
  refine ⟨A, B, (isRegularCommutingPairZeroFiber_iff K 2 (A, B)).mpr
    ⟨(isRegularCommutingPair_iff K 2 (A, B)).mpr ⟨hcomm, hdim⟩,
     isAdNilpotent_sl3_of_sq_eq_zero A (sl3NonCyclicWitnessA_sq K),
     isAdNilpotent_sl3_of_sq_eq_zero B (sl3NonCyclicWitnessB_sq K)⟩, fun hcomm' hcyc ↦ ?_⟩
  rw [hasCyclicVector_iff] at hcyc
  obtain ⟨v, hv⟩ := hcyc
  by_cases hv2 : v 2 = 0
  · obtain ⟨P, hP⟩ := hv ![0, 0, 1]
    have htail := evalPairHom_sl3_witness_tail hcomm' P v
    have hP2 : ((evalPairHom _ _ hcomm' P).mulVec v) 2 = 1 := congrFun hP 2
    rw [htail.2, hv2, mul_zero] at hP2; exact zero_ne_one hP2
  · obtain ⟨P, hP⟩ := hv ![0, 1, 0]
    have htail := evalPairHom_sl3_witness_tail hcomm' P v
    have hP1 : ((evalPairHom _ _ hcomm' P).mulVec v) 1 = 1 := congrFun hP 1
    have hP2 : ((evalPairHom _ _ hcomm' P).mulVec v) 2 = 0 := congrFun hP 2
    rw [htail.1] at hP1; rw [htail.2] at hP2
    have hc0 : P.coeff 0 = 0 := (mul_eq_zero.mp hP2).resolve_right hv2
    rw [hc0, zero_mul] at hP1; exact zero_ne_one hP1

end Sl3Witness

end AlgebraicGeometry

end
