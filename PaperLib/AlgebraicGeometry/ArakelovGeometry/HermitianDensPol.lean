module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Interpolation of Unramified Hermitian Representation Densities

Explicit polynomial interpolation of local representation densities for unramified Hermitian
lattices across all ranks and the closed central density derivative formula following
Y. Hironaka (1998, 1999) and S. S. Kudla and M. Rapoport (2011).

For an odd residue characteristic `p` and a rank-`n` unramified Hermitian lattice `T` with sorted
Jordan valuation exponents `b : Fin n → ℕ`, the local representation densities into unimodular
hyperbolic extensions `S ⊕ H_{2r}` interpolate via `hermitianDensPol p b` at `(-p)^{-r}`.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.HermitianDensPol

/-! ### Unramified Hermitian Jordan Invariants, Gram Matrices, and Local Sign Parity -/

/-- Canonical nondecreasing Jordan order `Monotone b` on `b : Fin n → ℕ`. -/
def IsJordanSorted {n : ℕ} (b : Fin n → ℕ) : Prop := Monotone b

/-- Total valuation weight `w(b) = ∑ i, b i` of an unramified Hermitian Jordan lattice. -/
def valWeight {n : ℕ} (b : Fin n → ℕ) : ℕ := ∑ i : Fin n, b i

/-- Local functional-equation sign `ε(b) = (-1)^{w(b)}` of an unramified Hermitian lattice. -/
def localSign {n : ℕ} (b : Fin n → ℕ) : ℤ := (-1 : ℤ) ^ valWeight b

/-- Coherent parity predicate `Even (valWeight b)`, characterizing local sign `+1`. -/
def IsCoherent {n : ℕ} (b : Fin n → ℕ) : Prop := Even (valWeight b)

/-- Incoherent parity predicate `Odd (valWeight b)`, characterizing local sign `-1`. -/
def IsIncoherent {n : ℕ} (b : Fin n → ℕ) : Prop := Odd (valWeight b)

/-- Quasi-canonical corank-at-most-two condition `∀ i, i + 2 < n → b i = 0`. -/
def IsQuasiCanonical {n : ℕ} (b : Fin n → ℕ) : Prop := ∀ i : Fin n, i.1 + 2 < n → b i = 0

/-- Diagonal Hermitian Jordan Gram matrix `diag(p^{b_1}, ..., p^{b_n})` over `ℤ`. -/
def jordanGram (p : ℕ) {n : ℕ} (b : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal fun i ↦ (p : ℤ) ^ b i

/-- Every constant valuation vector `fun _ ↦ c` is in sorted Jordan order. -/
theorem isJordanSorted_const (n c : ℕ) : IsJordanSorted (fun _ : Fin n ↦ c) := fun _ _ _ ↦ le_rfl

/-- Restricting a sorted Jordan valuation vector along `Fin.castSucc` preserves order. -/
theorem isJordanSorted_castSucc {n : ℕ} {b : Fin (n + 1) → ℕ} (hb : IsJordanSorted b) :
    IsJordanSorted (fun i : Fin n ↦ b i.castSucc) :=
  fun _ _ hij ↦ hb (Fin.castSucc_le_castSucc_iff.mpr hij)

/-- Prepending `0` via `Fin.cons 0 b` to any sorted vector `b` yields a sorted vector. -/
theorem isJordanSorted_zero_cons {n : ℕ} {b : Fin n → ℕ} (hb : IsJordanSorted b) :
    IsJordanSorted (Fin.cons 0 b) := by
  cases n with
  | zero => exact Fin.monotone_iff_le_succ.mpr fun i ↦ nomatch i
  | succ m =>
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ Fin.cases (Nat.zero_le _) (fun j ↦ ?_) i
    simp only [Fin.cons_succ]
    exact hb (Fin.castSucc_le_succ j)

/-- Inductive splitting of `valWeight` into the initial `n` entries and last entry. -/
@[scoped simp]
theorem valWeight_succ {n : ℕ} (b : Fin (n + 1) → ℕ) :
    valWeight b = valWeight (fun i : Fin n ↦ b i.castSucc) + b (Fin.last n) :=
  Fin.sum_univ_castSucc b

/-- Prepending `0` leaves the total valuation weight `valWeight` unchanged. -/
@[scoped simp]
theorem valWeight_zero_cons {n : ℕ} (b : Fin n → ℕ) : valWeight (Fin.cons 0 b) = valWeight b := by
  rw [valWeight, Fin.sum_univ_succ, Fin.cons_zero, zero_add]
  rfl

/-- Explicit valuation weight formula for a binary Hermitian lattice (`n = 2`). -/
theorem valWeight_pair (b : Fin 2 → ℕ) : valWeight b = b 0 + b 1 := Fin.sum_univ_two b

/-- Explicit valuation weight formula for a ternary Hermitian lattice (`n = 3`). -/
theorem valWeight_triple (b : Fin 3 → ℕ) : valWeight b = b 0 + b 1 + b 2 := Fin.sum_univ_three b

/-- Prepending `0` preserves incoherent parity. -/
theorem isIncoherent_zero_cons {n : ℕ} {b : Fin n → ℕ} (hb : IsIncoherent b) :
    IsIncoherent (Fin.cons 0 b) := by
  rwa [IsIncoherent, valWeight_zero_cons]

/-- The zero valuation vector of any rank `n` has coherent parity. -/
theorem isCoherent_zero_vec (n : ℕ) : IsCoherent (fun _ : Fin n ↦ 0) := by
  simp [IsCoherent, valWeight]

/-- Every valuation vector of rank `n ≤ 2` satisfies `IsQuasiCanonical`. -/
theorem isQuasiCanonical_of_le_two {n : ℕ} (hn : n ≤ 2) (b : Fin n → ℕ) : IsQuasiCanonical b :=
  fun _ hi ↦ by omega

/-- The local functional-equation sign squares to `1` and takes values in `{1, -1}`. -/
theorem localSign_sq_and_dichotomy {n : ℕ} (b : Fin n → ℕ) :
    localSign b * localSign b = 1 ∧ (localSign b = 1 ∨ localSign b = -1) := by
  refine ⟨?_, neg_one_pow_eq_or ℤ (valWeight b)⟩
  rw [localSign, ← pow_add, ← two_mul]
  exact Even.neg_one_pow ⟨valWeight b, two_mul (valWeight b)⟩

/-- In coherent parity, `localSign b = 1`. -/
theorem localSign_of_isCoherent {n : ℕ} {b : Fin n → ℕ} (hb : IsCoherent b) : localSign b = 1 :=
  hb.neg_one_pow

/-- In incoherent parity, `localSign b = -1`. -/
theorem localSign_of_isIncoherent {n : ℕ} {b : Fin n → ℕ} (hb : IsIncoherent b) :
    localSign b = -1 := hb.neg_one_pow

/-- Coherent and incoherent parities partition all valuation vectors disjointly. -/
theorem coherent_incoherent_partition {n : ℕ} (b : Fin n → ℕ) :
    (IsCoherent b ∨ IsIncoherent b) ∧ ¬ (IsCoherent b ∧ IsIncoherent b) :=
  ⟨Nat.even_or_odd (valWeight b), fun ⟨he, ho⟩ ↦ (Nat.not_even_iff_odd.mpr ho) he⟩

/-- Diagonal entry projection for `jordanGram`. -/
@[scoped simp]
theorem jordanGram_apply_diag (p : ℕ) {n : ℕ} (b : Fin n → ℕ) (i : Fin n) :
    jordanGram p b i i = (p : ℤ) ^ b i := Matrix.diagonal_apply_eq _ i

/-- Symmetry and exact determinant `p^{w(b)}` of `jordanGram p b`. -/
theorem jordanGram_transpose_and_det (p : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    (jordanGram p b).transpose = jordanGram p b ∧ (jordanGram p b).det = (p : ℤ) ^ valWeight b := by
  refine ⟨Matrix.diagonal_transpose _, ?_⟩
  rw [jordanGram, valWeight, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]

/-- For every `p ≥ 1`, `jordanGram p b` has strictly positive determinant. -/
theorem det_jordanGram_pos {p n : ℕ} (hp : 1 ≤ p) (b : Fin n → ℕ) : 0 < (jordanGram p b).det := by
  rw [(jordanGram_transpose_and_det p b).2]
  have hpz : (0 : ℤ) < (p : ℤ) := by omega
  positivity

/-! ### Unimodular Normalization Factor and Primitive Euler Polynomial -/

/-- Unimodular local representation density `α_p(S, S) = ∏_{k=1}^n (1 - (-p)^{-k})`. -/
def unimodFactor (p n : ℕ) : ℚ := ∏ k ∈ Finset.Icc 1 n, (1 - (-(p : ℚ)) ^ (-(k : ℤ)))

/-- Primitive unimodular factor polynomial `U_{p, n}(X) = ∏_{k=1}^n (1 - (-p)^{-k} X)`. -/
noncomputable def unimodPol (p n : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - Polynomial.C ((-(p : ℚ)) ^ (-(k : ℤ))) * Polynomial.X)

private theorem one_sub_neg_prime_zpow_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    0 < 1 - (-(p : ℚ)) ^ (-(k : ℤ)) := by
  have hp_ge_two : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpk_gt_one : (1 : ℚ) < (p : ℚ) ^ k := by
    linarith [pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ p) hk, pow_one (p : ℚ)]
  rw [zpow_neg, zpow_natCast]
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_pow]
    linarith [inv_lt_one_of_one_lt₀ hpk_gt_one]
  · rw [ho.neg_pow, inv_neg, sub_neg_eq_add]
    linarith [inv_pos.mpr (by linarith : (0 : ℚ) < (p : ℚ) ^ k)]

/-- Step recurrence for `unimodFactor p (n + 1)`. -/
@[scoped simp]
theorem unimodFactor_succ (p n : ℕ) :
    unimodFactor p (n + 1) = unimodFactor p n * (1 - (-(p : ℚ)) ^ (-((n + 1 : ℕ) : ℤ))) := by
  unfold unimodFactor
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := fun h ↦ by
    have h2 := (Finset.mem_Icc.mp h).2
    omega
  rw [hIcc, Finset.prod_insert hnotmem, mul_comm]

/-- For every `p ≥ 2` and `n : ℕ`, `unimodFactor p n` is strictly positive and nonzero. -/
theorem unimodFactor_pos_and_ne_zero {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    0 < unimodFactor p n ∧ unimodFactor p n ≠ 0 := by
  have hpos : 0 < unimodFactor p n :=
    Finset.prod_pos fun _ hk ↦ one_sub_neg_prime_zpow_pos hp (Finset.mem_Icc.mp hk).1
  exact ⟨hpos, ne_of_gt hpos⟩

/-- Evaluating `unimodPol p n` at `X = 1` recovers `unimodFactor p n`. -/
theorem unimodPol_eval_one (p n : ℕ) : (unimodPol p n).eval 1 = unimodFactor p n := by
  rw [unimodPol, unimodFactor, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Evaluating `unimodPol p n` at `X = (-p)^{-r}` gives the positive shifted product. -/
theorem unimodPol_eval_hyperbolic {p : ℕ} (hp : 2 ≤ p) (n r : ℕ) :
    (unimodPol p n).eval ((-(p : ℚ)) ^ (-(r : ℤ))) =
        ∏ k ∈ Finset.Icc 1 n, (1 - (-(p : ℚ)) ^ (-((r + k : ℕ) : ℤ))) ∧
      0 < (unimodPol p n).eval ((-(p : ℚ)) ^ (-(r : ℤ))) := by
  have hp_ne : (-(p : ℚ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have heq : (unimodPol p n).eval ((-(p : ℚ)) ^ (-(r : ℤ))) =
      ∏ k ∈ Finset.Icc 1 n, (1 - (-(p : ℚ)) ^ (-((r + k : ℕ) : ℤ))) := by
    rw [unimodPol, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, ← zpow_add₀ hp_ne]
    congr 2
    push_cast
    ring
  refine ⟨heq, heq ▸ Finset.prod_pos fun k hk ↦ ?_⟩
  have hk1 := (Finset.mem_Icc.mp hk).1
  exact one_sub_neg_prime_zpow_pos hp (by omega)

/-! ### Hironaka-Kudla-Rapoport Lattice-Modification and Density Polynomials -/

/-- Alternating geometric polynomial `G_m(X) = ∑_{j=0}^{m-1} (-X)^j` in `ℤ[X]`. -/
noncomputable def altGeomPol (m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range m, (-Polynomial.X : Polynomial ℤ) ^ j

/-- Integral Hironaka-Kudla-Rapoport lattice-modification polynomial `F_p(X, b)` in `ℤ[X]`. -/
noncomputable def modPol (p : ℕ) : {n : ℕ} → (Fin n → ℕ) → Polynomial ℤ
  | 0, _ => 1
  | m + 1, b =>
    let prev := modPol p (fun i : Fin m ↦ b i.castSucc)
    ∑ kr ∈ Finset.antidiagonal (valWeight (fun i : Fin m ↦ b i.castSucc)),
      Polynomial.C (prev.coeff kr.1 * (p : ℤ) ^ kr.1) *
        (altGeomPol (kr.2 + b (Fin.last m) + 1) - altGeomPol kr.1)

/-- Full Hironaka-Kudla-Rapoport local representation density polynomial in `ℚ[X]`. -/
noncomputable def hermitianDensPol (p : ℕ) {n : ℕ} (b : Fin n → ℕ) : Polynomial ℚ :=
  unimodPol p n * (modPol p b).map (Int.castRingHom ℚ)

/-- Interpolated local representation density of `T` into `S ⊕ H_{2r}` at `X = (-p)^{-r}`. -/
noncomputable def hyperbolicEval (p r : ℕ) {n : ℕ} (b : Fin n → ℕ) : ℚ :=
  (hermitianDensPol p b).eval ((-(p : ℚ)) ^ (-(r : ℤ)))

private theorem modPol_succ_eq (p : ℕ) {m : ℕ} (b : Fin (m + 1) → ℕ) :
    modPol p b = ∑ kr ∈ Finset.antidiagonal (valWeight (fun i : Fin m ↦ b i.castSucc)),
      Polynomial.C ((modPol p (fun i : Fin m ↦ b i.castSucc)).coeff kr.1 * (p : ℤ) ^ kr.1) *
        (altGeomPol (kr.2 + b (Fin.last m) + 1) - altGeomPol kr.1) := rfl

private theorem coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem eval_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem neg_X_pow_eq (m : ℕ) :
    (-Polynomial.X : Polynomial ℤ) ^ m = Polynomial.C ((-1 : ℤ) ^ m) * Polynomial.X ^ m := by
  induction m with
  | zero => simp
  | succ t iht =>
    rw [pow_succ, iht, pow_succ, pow_succ, Polynomial.C_mul, map_neg, map_one]
    ring

/-- Step identity for `altGeomPol (m + 1)`. -/
@[scoped simp]
theorem altGeomPol_succ (m : ℕ) :
    altGeomPol (m + 1) = altGeomPol m + (-Polynomial.X : Polynomial ℤ) ^ m :=
  Finset.sum_range_succ _ m

/-- Exact telescoping identity `(1 + X) * altGeomPol m = 1 - (-X)^m` in `ℤ[X]`. -/
theorem one_add_X_mul_altGeomPol (m : ℕ) :
    (1 + Polynomial.X) * altGeomPol m = 1 - (-Polynomial.X : Polynomial ℤ) ^ m := by
  induction m with
  | zero => simp [altGeomPol]
  | succ m ih =>
    rw [altGeomPol_succ, mul_add, ih, pow_succ]
    ring

/-- Difference telescoping `(1 + X) * (altGeomPol d - altGeomPol a) = (-X)^a - (-X)^d`. -/
theorem one_add_X_mul_altGeomPol_sub (a d : ℕ) :
    (1 + Polynomial.X) * (altGeomPol d - altGeomPol a) =
      (-Polynomial.X : Polynomial ℤ) ^ a - (-Polynomial.X : Polynomial ℤ) ^ d := by
  rw [mul_sub, one_add_X_mul_altGeomPol, one_add_X_mul_altGeomPol]
  ring

/-- Exact coefficient formula for `altGeomPol m`. -/
theorem coeff_altGeomPol (m k : ℕ) :
    (altGeomPol m).coeff k = if k < m then (-1 : ℤ) ^ k else 0 := by
  induction m with
  | zero => simp [altGeomPol]
  | succ m ih =>
    rw [altGeomPol_succ, Polynomial.coeff_add, ih, neg_X_pow_eq, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hkm : k < m
    · rw [ite_eq_left hkm, ite_eq_right (by omega), ite_eq_left (by omega), mul_zero, add_zero]
    · rw [ite_eq_right hkm, zero_add]
      by_cases heq : k = m
      · rw [heq, ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self m), mul_one]
      · rw [ite_eq_right heq, ite_eq_right (by omega), mul_zero]

/-- All coefficients of `modPol p b` strictly above `valWeight b` vanish. -/
theorem coeff_modPol_eq_zero_of_lt (p : ℕ) {n : ℕ} (b : Fin n → ℕ) {k : ℕ}
    (hk : valWeight b < k) : (modPol p b).coeff k = 0 := by
  cases n with
  | zero =>
    rw [modPol, Polynomial.coeff_one]
    exact ite_eq_right (by omega)
  | succ m =>
    rw [valWeight_succ] at hk
    rw [modPol_succ_eq, coeff_finset_sum]
    refine Finset.sum_eq_zero fun kr hkr ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hkr
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_altGeomPol, coeff_altGeomPol,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero]

private theorem poly_eq_sum_range_of_coeff_zero {P : Polynomial ℤ} {w : ℕ}
    (hw : ∀ k : ℕ, w < k → P.coeff k = 0) :
    P = ∑ k ∈ Finset.range (w + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
  ext k
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hle : k ≤ w
  · rw [Finset.sum_eq_single k (fun _ _ hjk ↦ ite_eq_right hjk.symm)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
    exact (ite_eq_left rfl).symm
  · rw [hw k (by omega)]
    refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
    have hlt := Finset.mem_range.mp hj
    exact ite_eq_right (by omega)

/-- **Katsurada-Hironaka Inductive Rank-Reduction Equation** in `ℤ[X]`. -/
theorem one_add_X_mul_modPol_succ (p : ℕ) {n : ℕ} (b : Fin (n + 1) → ℕ) :
    (1 + Polynomial.X) * modPol p b =
      (modPol p (fun i : Fin n ↦ b i.castSucc)).comp (Polynomial.C (-(p : ℤ)) * Polynomial.X) -
        ∑ kr ∈ Finset.antidiagonal (valWeight (fun i : Fin n ↦ b i.castSucc)),
          Polynomial.C ((modPol p (fun i : Fin n ↦ b i.castSucc)).coeff kr.1 * (p : ℤ) ^ kr.1) *
            (-Polynomial.X : Polynomial ℤ) ^ (kr.2 + b (Fin.last n) + 1) := by
  rw [modPol_succ_eq, Finset.mul_sum]
  set prev := modPol p (fun i : Fin n ↦ b i.castSucc)
  set wPrev := valWeight (fun i : Fin n ↦ b i.castSucc)
  have hstep : ∀ kr ∈ Finset.antidiagonal wPrev,
      (1 + Polynomial.X) * (Polynomial.C (prev.coeff kr.1 * (p : ℤ) ^ kr.1) *
          (altGeomPol (kr.2 + b (Fin.last n) + 1) - altGeomPol kr.1)) =
        Polynomial.C (prev.coeff kr.1 * (p : ℤ) ^ kr.1) * (-Polynomial.X) ^ kr.1 -
          Polynomial.C (prev.coeff kr.1 * (p : ℤ) ^ kr.1) *
            (-Polynomial.X) ^ (kr.2 + b (Fin.last n) + 1) := fun kr _ ↦ by
    rw [← mul_assoc, mul_comm (1 + Polynomial.X), mul_assoc, one_add_X_mul_altGeomPol_sub, mul_sub]
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib]
  congr 1
  have hprev_sum : prev = _ := poly_eq_sum_range_of_coeff_zero
    (fun k hk ↦ coeff_modPol_eq_zero_of_lt p (fun i : Fin n ↦ b i.castSucc) hk)
  conv_rhs => rw [hprev_sum]
  rw [Polynomial.sum_comp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k _ ↦ Polynomial.C (prev.coeff k * (p : ℤ) ^ k) * (-Polynomial.X) ^ k) wPrev]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : (Polynomial.C (-(p : ℤ)) * Polynomial.X) ^ k =
      Polynomial.C ((p : ℤ) ^ k) * (-Polynomial.X : Polynomial ℤ) ^ k := by
    rw [mul_pow, ← map_pow, neg_X_pow_eq, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    rw [show -(p : ℤ) = (-1 : ℤ) * (p : ℤ) by ring, mul_pow, mul_comm]
  rw [hpow, ← mul_assoc, ← Polynomial.C_mul]

/-- Pointwise rational recurrence `(1 + x) F_p(x, b) = F_p(-p x, b') - (-x)^{w+1} F_p(-p x⁻¹, b')`
for `x ≠ 0`. -/
theorem eval_modPol_succ_rat (p : ℕ) {n : ℕ} (b : Fin (n + 1) → ℕ) {x : ℚ} (hx : x ≠ 0) :
    (1 + x) * ((modPol p b).map (Int.castRingHom ℚ)).eval x =
      ((modPol p (fun i : Fin n ↦ b i.castSucc)).map (Int.castRingHom ℚ)).eval (-(p : ℚ) * x) -
        (-x) ^ (valWeight b + 1) *
          ((modPol p (fun i : Fin n ↦ b i.castSucc)).map (Int.castRingHom ℚ)).eval
            (-(p : ℚ) * x⁻¹) := by
  have hid := congrArg (fun Q : Polynomial ℤ ↦ (Q.map (Int.castRingHom ℚ)).eval x)
    (one_add_X_mul_modPol_succ p b)
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.map_sub, Polynomial.eval_sub] at hid
  rw [hid]
  set prev := modPol p (fun i : Fin n ↦ b i.castSucc)
  set wPrev := valWeight (fun i : Fin n ↦ b i.castSucc)
  congr 1
  · rw [Polynomial.map_comp, Polynomial.eval_comp]
    simp [neg_mul]
  · rw [Polynomial.map_sum, eval_finset_sum]
    have hprev_sum : prev = _ := poly_eq_sum_range_of_coeff_zero
      (fun k hk ↦ coeff_modPol_eq_zero_of_lt p (fun i : Fin n ↦ b i.castSucc) hk)
    conv_rhs => rw [hprev_sum]
    rw [Polynomial.map_sum, eval_finset_sum, Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k r ↦ Polynomial.eval x
        (Polynomial.map (Int.castRingHom ℚ) (Polynomial.C (prev.coeff k * (p : ℤ) ^ k) *
          (-Polynomial.X) ^ (r + b (Fin.last n) + 1)))) wPrev]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ wPrev := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_X]
    have hexp : k + (wPrev - k + b (Fin.last n) + 1) = valWeight b + 1 := by
      rw [valWeight_succ]
      omega
    have hneg_x_ne : -x ≠ 0 := neg_ne_zero.mpr hx
    have hpow_split : (-x) ^ (valWeight b + 1) * (-(p : ℚ) * x⁻¹) ^ k =
        (p : ℚ) ^ k * (-x) ^ (wPrev - k + b (Fin.last n) + 1) := by
      rw [← hexp, pow_add, show -(p : ℚ) * x⁻¹ = (p : ℚ) * (-x)⁻¹ by ring, mul_pow, inv_pow]
      field_simp [hneg_x_ne]
    linear_combination (prev.coeff k : ℚ) * hpow_split.symm

/-- **Unimodular Orthogonal Splitting**: prepending `0` leaves `modPol` invariant. -/
@[scoped simp]
theorem modPol_zero_cons (p : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    modPol p (Fin.cons 0 b) = modPol p b := by
  induction n with
  | zero =>
    let c0 := @Fin.cons _ (fun _ ↦ ℕ) 0 b
    change modPol p c0 = modPol p b
    have hw0 : valWeight (fun i ↦ c0 i.castSucc) = 0 := by simp [valWeight]
    have hprev0 : modPol p (fun i ↦ c0 i.castSucc) = 1 := rfl
    have hlast0 : c0 (Fin.last 0) = 0 := rfl
    rw [modPol_succ_eq, hw0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hprev0, hlast0]
    simp [altGeomPol, modPol]
  | succ m ih =>
    let c := @Fin.cons _ (fun _ ↦ ℕ) 0 b
    change modPol p c = modPol p b
    have hcast : (fun i : Fin (m + 1) ↦ c i.castSucc) =
        Fin.cons 0 (fun i : Fin m ↦ b i.castSucc) := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have hlast : c (Fin.last (m + 1)) = b (Fin.last m) := by
      dsimp only [c]
      rw [← Fin.succ_last m, Fin.cons_succ]
    rw [modPol_succ_eq p c, modPol_succ_eq p b, hcast, ih (fun i : Fin m ↦ b i.castSucc),
      valWeight_zero_cons, hlast]

/-- At `b = 0`, `modPol p 0 = 1` across every rank `n`. -/
@[scoped simp]
theorem modPol_zero_vec (p n : ℕ) : modPol p (fun _ : Fin n ↦ 0) = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hcons : (fun _ : Fin (m + 1) ↦ (0 : ℕ)) = Fin.cons 0 (fun _ : Fin m ↦ 0) :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcons, modPol_zero_cons, ih]

/-- At `b = 0`, `hermitianDensPol` equals `unimodPol p n` and `hyperbolicEval` reproduces
the shifted unimodular product across all hyperbolic ranks `r`. -/
theorem hermitianDensPol_zero_vec_eval {p : ℕ} (hp : 2 ≤ p) (n r : ℕ) :
    hermitianDensPol p (fun _ : Fin n ↦ 0) = unimodPol p n ∧
      hyperbolicEval p r (fun _ : Fin n ↦ 0) =
        ∏ k ∈ Finset.Icc 1 n, (1 - (-(p : ℚ)) ^ (-((r + k : ℕ) : ℤ))) := by
  have hpol : hermitianDensPol p (fun _ : Fin n ↦ 0) = unimodPol p n := by
    rw [hermitianDensPol, modPol_zero_vec, Polynomial.map_one, mul_one]
  refine ⟨hpol, ?_⟩
  rw [hyperbolicEval, hpol, (unimodPol_eval_hyperbolic hp n r).1]

private theorem modPol_castSucc_pair (p : ℕ) (b : Fin 2 → ℕ) :
    modPol p (fun i ↦ b i.castSucc) = altGeomPol (b 0 + 1) ∧
      valWeight (fun i ↦ b i.castSucc) = b 0 := by
  refine ⟨?_, by simp [valWeight]⟩
  rw [modPol_succ_eq]
  have hw0 : valWeight (fun i ↦ (fun j ↦ b j.castSucc) i.castSucc) = 0 := by simp [valWeight]
  have hprev0 : modPol p (fun i ↦ (fun j ↦ b j.castSucc) i.castSucc) = 1 := rfl
  have hlast0 : b (Fin.last 0).castSucc = b 0 := rfl
  rw [hw0, hprev0, hlast0, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp [altGeomPol]

private theorem binary_term_expand (p j len : ℕ) :
    Polynomial.C ((p : ℤ) ^ j) * Polynomial.X ^ j * altGeomPol len =
      ∑ m ∈ Finset.range len,
        Polynomial.C ((-1 : ℤ) ^ m * (p : ℤ) ^ j) * Polynomial.X ^ (j + m) := by
  unfold altGeomPol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [neg_X_pow_eq, Polynomial.C_mul, pow_add]
  ring

/-- **Explicit Closed Binary Polynomial Formula (`n = 2`)** for sorted `b : Fin 2 → ℕ`. -/
theorem modPol_rank_two_closed (p : ℕ) (b : Fin 2 → ℕ) (hb : IsJordanSorted b) :
    modPol p b = ∑ j ∈ Finset.range (b 0 + 1),
      Polynomial.C ((p : ℤ) ^ j) * Polynomial.X ^ j * altGeomPol (b 0 + b 1 - 2 * j + 1) := by
  have hb01 : b 0 ≤ b 1 := hb (by decide : (0 : Fin 2) ≤ 1)
  obtain ⟨hprev1, hw1⟩ := modPol_castSucc_pair p b
  have hlast1 : b (Fin.last 1) = b 1 := rfl
  rw [modPol_succ_eq, hprev1, hw1, hlast1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j r ↦ Polynomial.C ((altGeomPol (b 0 + 1)).coeff j * (p : ℤ) ^ j) *
      (altGeomPol (r + b 1 + 1) - altGeomPol j)) (b 0)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ b 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsplit_len : b 0 - j + b 1 + 1 = j + (b 0 + b 1 - 2 * j + 1) := by omega
  have halt_diff : altGeomPol (j + (b 0 + b 1 - 2 * j + 1)) - altGeomPol j =
      (-Polynomial.X : Polynomial ℤ) ^ j * altGeomPol (b 0 + b 1 - 2 * j + 1) := by
    rw [altGeomPol, altGeomPol, altGeomPol, Finset.sum_range_add, add_sub_cancel_left,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ pow_add _ _ _
  have hsign : (-1 : ℤ) ^ j * (p : ℤ) ^ j * (-1 : ℤ) ^ j = (p : ℤ) ^ j := by
    rw [mul_right_comm, ← pow_add, ← two_mul, Even.neg_one_pow ⟨j, two_mul j⟩, one_mul]
  rw [coeff_altGeomPol, ite_eq_left (by omega : j < b 0 + 1), hsplit_len, halt_diff, neg_X_pow_eq,
    ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, hsign]

/-- **Explicit Closed Ternary Polynomial Formula (`n = 3`)** for sorted `b : Fin 3 → ℕ`. -/
theorem modPol_rank_three_closed (p : ℕ) (b : Fin 3 → ℕ) (hb : IsJordanSorted b) :
    modPol p b = ∑ j ∈ Finset.range (b 0 + 1), ∑ m ∈ Finset.range (b 0 + b 1 - 2 * j + 1),
      Polynomial.C ((-1 : ℤ) ^ m * (p : ℤ) ^ (2 * j + m)) *
        (altGeomPol (valWeight b + 1 - (j + m)) - altGeomPol (j + m)) := by
  have hb01 : b 0 ≤ b 1 := hb (by decide : (0 : Fin 3) ≤ 1)
  have hprev2 := modPol_rank_two_closed p (fun i : Fin 2 ↦ b i.castSucc)
    (isJordanSorted_castSucc hb)
  have hc0 : b (Fin.castSucc (0 : Fin 2)) = b 0 := rfl
  have hc1 : b (Fin.castSucc (1 : Fin 2)) = b 1 := rfl
  rw [hc0, hc1] at hprev2
  have hw2 : valWeight (fun i : Fin 2 ↦ b i.castSucc) = b 0 + b 1 := (valWeight_pair _).trans rfl
  have hlast2 : b (Fin.last 2) = b 2 := rfl
  rw [modPol_succ_eq, hw2, hlast2, hprev2]
  have hant2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k r ↦ Polynomial.C ((∑ j ∈ Finset.range (b 0 + 1), Polynomial.C ((p : ℤ) ^ j) *
      Polynomial.X ^ j * altGeomPol (b 0 + b 1 - 2 * j + 1)).coeff k * (p : ℤ) ^ k) *
      (altGeomPol (r + b 2 + 1) - altGeomPol k)) (b 0 + b 1)
  rw [hant2]
  simp_rw [binary_term_expand]
  have hswap : ∀ k ∈ Finset.range (b 0 + b 1 + 1),
      Polynomial.C ((∑ j ∈ Finset.range (b 0 + 1), ∑ m ∈ Finset.range (b 0 + b 1 - 2 * j + 1),
          Polynomial.C ((-1 : ℤ) ^ m * (p : ℤ) ^ j) * Polynomial.X ^ (j + m)).coeff k *
          (p : ℤ) ^ k) * (altGeomPol (b 0 + b 1 - k + b 2 + 1) - altGeomPol k) =
        ∑ j ∈ Finset.range (b 0 + 1), ∑ m ∈ Finset.range (b 0 + b 1 - 2 * j + 1),
          if j + m = k then Polynomial.C ((-1 : ℤ) ^ m * (p : ℤ) ^ (2 * j + m)) *
            (altGeomPol (valWeight b + 1 - (j + m)) - altGeomPol (j + m)) else 0 := fun k hk ↦ by
    simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hjm : j + m = k
    · subst hjm
      have hk_le : j + m ≤ b 0 + b 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hw_eq : b 0 + b 1 - (j + m) + b 2 + 1 = valWeight b + 1 - (j + m) := by
        rw [valWeight_triple]
        omega
      have hp_exp : (-1 : ℤ) ^ m * (p : ℤ) ^ j * 1 * (p : ℤ) ^ (j + m) =
          (-1 : ℤ) ^ m * (p : ℤ) ^ (2 * j + m) := by
        rw [mul_one, mul_assoc, ← pow_add, show j + (j + m) = 2 * j + m by omega]
      rw [ite_eq_left rfl, ite_eq_left rfl, hw_eq, hp_exp]
    · rw [ite_eq_right (Ne.symm hjm), ite_eq_right hjm]
      simp
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hm_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Finset.sum_eq_single (j + m) (fun _ _ hkj ↦ ite_eq_right hkj.symm)
    (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
  exact ite_eq_left rfl

/-! ### Palindromic Functional Equation and Incoherent Central Vanishing -/

/-- Degree-`w` polynomial reversal `reciprocityPol w P = ∑_{k + r = w} P.coeff k * X^r`. -/
noncomputable def reciprocityPol (w : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ kr ∈ Finset.antidiagonal w, Polynomial.C (P.coeff kr.1) * Polynomial.X ^ kr.2

/-- Exact coefficient reversal of `reciprocityPol w P` for `(k, r)` on the `w`-antidiagonal. -/
theorem coeff_reciprocityPol {w : ℕ} (P : Polynomial ℤ) {k r : ℕ} (hkr : k + r = w) :
    (reciprocityPol w P).coeff r = P.coeff k := by
  rw [reciprocityPol, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (k, r) (fun uv huv hne ↦ ?_)
    (fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr hkr)))]
  · exact ite_eq_left rfl
  · have huv_sum := Finset.mem_antidiagonal.mp huv
    exact ite_eq_right fun hr_eq ↦ hne (Prod.ext (by omega) hr_eq.symm)

/-- Pointwise rational evaluation `(reciprocityPol w P)(x) = x^w P(x⁻¹)` for `x ≠ 0`. -/
theorem eval_reciprocityPol_rat {w : ℕ} {P : Polynomial ℤ}
    (hw : ∀ k : ℕ, w < k → P.coeff k = 0) {x : ℚ} (hx : x ≠ 0) :
    ((reciprocityPol w P).map (Int.castRingHom ℚ)).eval x =
      x ^ w * (P.map (Int.castRingHom ℚ)).eval x⁻¹ := by
  rw [reciprocityPol, Polynomial.map_sum, eval_finset_sum]
  conv_rhs => rw [poly_eq_sum_range_of_coeff_zero hw]
  rw [Polynomial.map_sum, eval_finset_sum, Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k r ↦ Polynomial.eval x
      (Polynomial.map (Int.castRingHom ℚ) (Polynomial.C (P.coeff k) * Polynomial.X ^ r))) w]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, inv_pow]
  have hsplit : x ^ w * (x ^ k)⁻¹ = x ^ (w - k) := by
    conv_lhs => rw [show w = w - k + k by omega, pow_add]
    field_simp [hx]
  linear_combination (P.coeff k : ℚ) * hsplit.symm

private theorem coeff_altGeomPol_sub_symm {w a d j s : ℕ} (had : a + d = w + 1) (hjs : j + s = w) :
    (altGeomPol d - altGeomPol a).coeff s =
      (-1 : ℤ) ^ w * (altGeomPol d - altGeomPol a).coeff j := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_altGeomPol, coeff_altGeomPol,
    coeff_altGeomPol, coeff_altGeomPol]
  have hpow : (-1 : ℤ) ^ s = (-1 : ℤ) ^ w * (-1 : ℤ) ^ j := by
    rw [← hjs, add_comm j s, pow_add, mul_assoc, ← pow_add, ← two_mul,
      Even.neg_one_pow ⟨j, two_mul j⟩, mul_one]
  by_cases hjd : j < d
  · rw [ite_eq_left hjd, ite_eq_right (by omega : ¬ s < a)]
    by_cases hja : j < a
    · rw [ite_eq_left hja, ite_eq_right (by omega : ¬ s < d), sub_self, sub_self, mul_zero]
    · rw [ite_eq_right hja, ite_eq_left (by omega : s < d), hpow]
      ring
  · rw [ite_eq_right hjd, ite_eq_left (by omega : s < a)]
    by_cases hja : j < a
    · rw [ite_eq_left hja, ite_eq_right (by omega : ¬ s < d), hpow]
      ring
    · rw [ite_eq_right hja, ite_eq_left (by omega : s < d), sub_self, sub_self, mul_zero]

/-- **Palindromic and Skew-Palindromic Functional Equation of `modPol` in `ℤ[X]`**. -/
theorem reciprocityPol_modPol (p : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    reciprocityPol (valWeight b) (modPol p b) = Polynomial.C (localSign b) * modPol p b := by
  ext s
  by_cases hs : s ≤ valWeight b
  · have hjs : s + (valWeight b - s) = valWeight b := by omega
    rw [coeff_reciprocityPol (modPol p b) (by omega : (valWeight b - s) + s = valWeight b),
      Polynomial.coeff_C_mul]
    cases n with
    | zero =>
      have hw0 : valWeight b = 0 := by simp [valWeight]
      have hs0 : s = 0 := by omega
      simp [hs0, modPol, localSign, hw0]
    | succ m =>
      rw [modPol_succ_eq, coeff_finset_sum, coeff_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun kr hkr ↦ ?_
      have hkr_sum := Finset.mem_antidiagonal.mp hkr
      have had : kr.1 + (kr.2 + b (Fin.last m) + 1) = valWeight b + 1 := by
        rw [valWeight_succ]
        omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_altGeomPol_sub_symm had hjs,
        localSign]
      ring
  · rw [Polynomial.coeff_C_mul, coeff_modPol_eq_zero_of_lt p b (by omega), mul_zero,
      reciprocityPol, coeff_finset_sum]
    refine Finset.sum_eq_zero fun kr hkr ↦ ?_
    have hkr_sum := Finset.mem_antidiagonal.mp hkr
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Rational functional equation `x^{w(b)} F_p(x⁻¹, b) = localSign(b) * F_p(x, b)` (`x ≠ 0`). -/
theorem modPol_functional_equation_rat (p : ℕ) {n : ℕ} (b : Fin n → ℕ) {x : ℚ} (hx : x ≠ 0) :
    x ^ valWeight b * ((modPol p b).map (Int.castRingHom ℚ)).eval x⁻¹ =
      (localSign b : ℚ) * ((modPol p b).map (Int.castRingHom ℚ)).eval x := by
  rw [← eval_reciprocityPol_rat (fun k hk ↦ coeff_modPol_eq_zero_of_lt p b hk) hx,
    reciprocityPol_modPol]
  simp

/-- **Incoherent Central Vanishing of `modPol`**: `F_p(1, b) = 0` and `(X - 1) ∣ F_p(X, b)`. -/
theorem modPol_eval_one_eq_zero_and_dvd (p : ℕ) {n : ℕ} {b : Fin n → ℕ} (hb : IsIncoherent b) :
    (modPol p b).eval 1 = 0 ∧ (Polynomial.X - 1 : Polynomial ℤ) ∣ modPol p b := by
  have heval : (modPol p b).eval 1 = 0 := by
    have hfe := modPol_functional_equation_rat p b (x := (1 : ℚ)) one_ne_zero
    rw [one_pow, one_mul, inv_one, localSign_of_isIncoherent hb] at hfe
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, Polynomial.eval_map,
      Polynomial.eval₂_at_one, Int.coe_castRingHom] at hfe
    exact_mod_cast (by linarith : (((modPol p b).eval 1 : ℤ) : ℚ) = 0)
  refine ⟨heval, ?_⟩
  rwa [show (1 : Polynomial ℤ) = Polynomial.C 1 by simp, Polynomial.dvd_iff_isRoot]

/-- **Incoherent Central Vanishing of `hermitianDensPol`** at `X = 1`. -/
theorem X_sub_one_dvd_hermitianDensPol (p : ℕ) {n : ℕ} {b : Fin n → ℕ} (hb : IsIncoherent b) :
    (hermitianDensPol p b).eval 1 = 0 ∧ hyperbolicEval p 0 b = 0 ∧
      (Polynomial.X - 1 : Polynomial ℚ) ∣ hermitianDensPol p b := by
  have hm0 := (modPol_eval_one_eq_zero_and_dvd p hb).1
  have hev : (hermitianDensPol p b).eval 1 = 0 := by
    rw [hermitianDensPol, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_one, hm0,
      map_zero, mul_zero]
  refine ⟨hev, by simpa [hyperbolicEval] using hev, ?_⟩
  rwa [show (1 : Polynomial ℚ) = Polynomial.C 1 by simp, Polynomial.dvd_iff_isRoot]

/-- **Coherent Nonvanishing Sharpness at `b = 0`** for `p ≥ 2`. -/
theorem coherent_zero_vec_nonvanishing {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    IsCoherent (fun _ : Fin n ↦ 0) ∧ 0 < (hermitianDensPol p (fun _ : Fin n ↦ 0)).eval 1 ∧
      ¬ ((Polynomial.X - 1 : Polynomial ℚ) ∣ hermitianDensPol p (fun _ : Fin n ↦ 0)) := by
  have hpos : 0 < (hermitianDensPol p (fun _ : Fin n ↦ 0)).eval 1 := by
    rw [(hermitianDensPol_zero_vec_eval hp n 0).1, unimodPol_eval_one]
    exact (unimodFactor_pos_and_ne_zero hp n).1
  refine ⟨isCoherent_zero_vec n, hpos, fun hdvd ↦ ?_⟩
  rw [show (1 : Polynomial ℚ) = Polynomial.C 1 by simp, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def] at hdvd
  linarith

/-! ### Kudla-Rapoport Theorem 3.6: Closed Central Density Derivative and Positivity -/

/-- Normalized central Hermitian representation density derivative
`∂Den_p(b) = - α'_p(1, S, T) / α_p(S, S)` in `ℚ`. -/
noncomputable def centralDensDeriv (p : ℕ) {n : ℕ} (b : Fin n → ℕ) : ℚ :=
  -((Polynomial.derivative (hermitianDensPol p b)).eval 1) / unimodFactor p n

/-- Explicit binary Gross-Keating / Kudla-Rapoport intersection sum over `ℤ`. -/
def binaryGkSum (p b0 b1 : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (b0 + 1), (p : ℤ) ^ j * (((b0 : ℤ) + (b1 : ℤ) + 1 - 2 * (j : ℤ)) / 2)

/-- Explicit ternary Kudla-Rapoport double sum over `ℤ`. -/
def ternaryKrSum (p b0 b1 b2 : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (b0 + 1), if 2 * j ≤ b0 + b1 then
    ∑ m ∈ Finset.range (b0 + b1 - 2 * j + 1), (-1 : ℤ) ^ j * (p : ℤ) ^ (2 * j + m) *
      (((b0 : ℤ) + (b1 : ℤ) + (b2 : ℤ) + 1 - 2 * ((j + m : ℕ) : ℤ)) / 2) else 0

/-- **Leibniz Reduction in Incoherent Parity**: `centralDensDeriv p b = - F'_p(1, b) ∈ ℤ`. -/
theorem centralDensDeriv_eq_neg_deriv_modPol {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    {b : Fin n → ℕ} (hb : IsIncoherent b) :
    centralDensDeriv p b = ((-(Polynomial.derivative (modPol p b)).eval 1 : ℤ) : ℚ) ∧
      ∃ z : ℤ, centralDensDeriv p b = (z : ℚ) := by
  have hm0 := (modPol_eval_one_eq_zero_and_dvd p hb).1
  have hunz := (unimodFactor_pos_and_ne_zero hp n).2
  have heq : centralDensDeriv p b = ((-(Polynomial.derivative (modPol p b)).eval 1 : ℤ) : ℚ) := by
    rw [centralDensDeriv, hermitianDensPol, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_one, hm0,
      map_zero, mul_zero, zero_add, unimodPol_eval_one, Polynomial.derivative_map,
      Polynomial.eval_map, Polynomial.eval₂_at_one]
    simp only [Int.coe_castRingHom, Int.cast_neg]
    rw [neg_div, mul_div_cancel_left₀ _ hunz]
  exact ⟨heq, ⟨-(Polynomial.derivative (modPol p b)).eval 1, heq⟩⟩

/-- Prepending `0` leaves `centralDensDeriv` unchanged for every `p ≥ 2` and incoherent `b`. -/
theorem centralDensDeriv_zero_cons {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {b : Fin n → ℕ}
    (hb : IsIncoherent b) : centralDensDeriv p (Fin.cons 0 b) = centralDensDeriv p b := by
  rw [(centralDensDeriv_eq_neg_deriv_modPol hp (isIncoherent_zero_cons hb)).1,
    (centralDensDeriv_eq_neg_deriv_modPol hp hb).1, modPol_zero_cons]

private theorem altGeomPol_eval_add_two_deriv_eval_one (m : ℕ) :
    (altGeomPol m).eval 1 + 2 * (Polynomial.derivative (altGeomPol m)).eval 1 =
      -(m : ℤ) * (-1 : ℤ) ^ m := by
  have hderiv_rhs : ∀ t : ℕ, (Polynomial.derivative ((-Polynomial.X : Polynomial ℤ) ^ t)).eval 1 =
      (t : ℤ) * (-1 : ℤ) ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, ih, Polynomial.derivative_neg, Polynomial.derivative_X]
      simp only [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
        Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  have hid := congrArg (fun Q ↦ (Polynomial.derivative Q).eval 1) (one_add_X_mul_altGeomPol m)
  rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add,
    Polynomial.eval_one, one_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    show (1 + 1 : ℤ) = 2 by norm_num, Polynomial.derivative_sub, Polynomial.derivative_one,
    zero_sub, Polynomial.eval_neg, hderiv_rhs m] at hid
  linarith

private theorem neg_deriv_altGeomPol_sub_of_even_sum {a d : ℕ} (heven : Even (a + d)) :
    -(Polynomial.derivative (altGeomPol d - altGeomPol a)).eval 1 =
      (-1 : ℤ) ^ a * (((d : ℤ) - (a : ℤ)) / 2) := by
  obtain ⟨t, ht⟩ := heven
  have hpar : (-1 : ℤ) ^ d = (-1 : ℤ) ^ a := by
    have h1 : (-1 : ℤ) ^ a * (-1 : ℤ) ^ d = 1 := by
      rw [← pow_add, ht, ← two_mul]
      exact Even.neg_one_pow ⟨t, two_mul t⟩
    rcases neg_one_pow_eq_or ℤ a with ha | ha
    · rw [ha, one_mul] at h1
      rw [h1, ha]
    · rw [ha, neg_one_mul, neg_eq_iff_eq_neg] at h1
      rw [h1, ha]
  have heval_eq : (altGeomPol d).eval 1 = (altGeomPol a).eval 1 := by
    have h1 := congrArg (Polynomial.eval 1) (one_add_X_mul_altGeomPol d)
    have h2 := congrArg (Polynomial.eval 1) (one_add_X_mul_altGeomPol a)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_neg] at h1 h2
    rw [hpar] at h1
    linarith
  have hd_id := altGeomPol_eval_add_two_deriv_eval_one d
  have ha_id := altGeomPol_eval_add_two_deriv_eval_one a
  rw [hpar, heval_eq] at hd_id
  have hda_even : (d : ℤ) - (a : ℤ) = 2 * ((t : ℤ) - (a : ℤ)) := by omega
  have htwo_deriv : -2 * (Polynomial.derivative (altGeomPol d - altGeomPol a)).eval 1 =
      (-1 : ℤ) ^ a * (2 * ((t : ℤ) - (a : ℤ))) := by
    rw [← hda_even, Polynomial.derivative_sub, Polynomial.eval_sub]
    linarith
  rw [hda_even, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  linarith

/-- **Kudla-Rapoport Theorem 3.6 (Arbitrary-Rank Central Density Derivative Formula)**. -/
theorem kudla_rapoport_centralDensDeriv_succ {p n : ℕ} (hp : 2 ≤ p)
    (b : Fin (n + 1) → ℕ) (hb : IsIncoherent b) :
    centralDensDeriv p b = ((∑ k ∈ Finset.range (valWeight (fun i : Fin n ↦ b i.castSucc) + 1),
      (modPol p (fun i : Fin n ↦ b i.castSucc)).coeff k * (-(p : ℤ)) ^ k *
        (((valWeight b : ℤ) + 1 - 2 * (k : ℤ)) / 2) : ℤ) : ℚ) := by
  rw [(centralDensDeriv_eq_neg_deriv_modPol hp hb).1, modPol_succ_eq]
  congr 1
  set prev := modPol p (fun i : Fin n ↦ b i.castSucc)
  set wPrev := valWeight (fun i : Fin n ↦ b i.castSucc)
  rw [map_sum Polynomial.derivative, eval_finset_sum, ← Finset.sum_neg_distrib,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k r ↦ -(Polynomial.derivative
      (Polynomial.C (prev.coeff k * (p : ℤ) ^ k) *
        (altGeomPol (r + b (Fin.last n) + 1) - altGeomPol k))).eval 1) wPrev]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ wPrev := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  set dLen := wPrev - k + b (Fin.last n) + 1
  obtain ⟨t, ht⟩ := hb
  have heven : Even (k + dLen) := by
    rw [valWeight_succ] at ht
    exact ⟨t + 1, by omega⟩
  have hterm := neg_deriv_altGeomPol_sub_of_even_sum heven
  have hdiff_eq : (dLen : ℤ) - (k : ℤ) = (valWeight b : ℤ) + 1 - 2 * (k : ℤ) := by
    rw [valWeight_succ]
    omega
  rw [hdiff_eq] at hterm
  rw [show -(prev.coeff k * (p : ℤ) ^ k *
      (Polynomial.derivative (altGeomPol dLen - altGeomPol k)).eval 1) =
    prev.coeff k * (p : ℤ) ^ k *
      (-(Polynomial.derivative (altGeomPol dLen - altGeomPol k)).eval 1) by ring, hterm,
    show (-(p : ℤ)) ^ k = (-1 : ℤ) ^ k * (p : ℤ) ^ k by
      rw [neg_eq_neg_one_mul (p : ℤ), mul_pow]]
  ring

/-- **Arbitrary-Rank Inductive Valuation Shift (`b_n ↦ b_n + 2`)**. -/
theorem centralDensDeriv_add_two_last {p n : ℕ} (hp : 2 ≤ p)
    (b : Fin (n + 1) → ℕ) (hb : IsIncoherent b) :
    IsIncoherent (Function.update b (Fin.last n) (b (Fin.last n) + 2)) ∧
      centralDensDeriv p (Function.update b (Fin.last n) (b (Fin.last n) + 2)) =
        centralDensDeriv p b +
          (((modPol p (fun i : Fin n ↦ b i.castSucc)).eval (-(p : ℤ)) : ℤ) : ℚ) := by
  set bUp := Function.update b (Fin.last n) (b (Fin.last n) + 2)
  have hcast : (fun i : Fin n ↦ bUp i.castSucc) = (fun i : Fin n ↦ b i.castSucc) :=
    funext fun i ↦ Function.update_of_ne (Fin.castSucc_ne_last i) _ b
  have hw_up : valWeight bUp = valWeight b + 2 := by
    rw [valWeight_succ bUp, hcast, valWeight_succ b]
    dsimp only [bUp]
    rw [Function.update_self, ← add_assoc]
  obtain ⟨t, ht⟩ := hb
  have hb_up : IsIncoherent bUp := ⟨t + 1, by omega⟩
  refine ⟨hb_up, ?_⟩
  rw [kudla_rapoport_centralDensDeriv_succ hp bUp hb_up,
    kudla_rapoport_centralDensDeriv_succ hp b ⟨t, ht⟩, hcast, hw_up]
  set prev := modPol p (fun i : Fin n ↦ b i.castSucc)
  set wPrev := valWeight (fun i : Fin n ↦ b i.castSucc)
  have hprev_sum : prev = _ := poly_eq_sum_range_of_coeff_zero
    (fun k hk ↦ coeff_modPol_eq_zero_of_lt p (fun i : Fin n ↦ b i.castSucc) hk)
  have heval_prev : prev.eval (-(p : ℤ)) =
      ∑ k ∈ Finset.range (wPrev + 1), prev.coeff k * (-(p : ℤ)) ^ k := by
    conv_lhs => rw [hprev_sum]
    rw [eval_finset_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [heval_prev, ← Int.cast_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiv_add : (((valWeight b + 2 : ℕ) : ℤ) + 1 - 2 * (k : ℤ)) / 2 =
      (((valWeight b : ℤ) + 1 - 2 * (k : ℤ)) / 2) + 1 := by
    rw [show ((valWeight b + 2 : ℕ) : ℤ) + 1 - 2 * (k : ℤ) = 2 * ((t : ℤ) + 2 - (k : ℤ)) by omega,
      show (valWeight b : ℤ) + 1 - 2 * (k : ℤ) = 2 * ((t : ℤ) + 1 - (k : ℤ)) by omega,
      Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    ring
  rw [hdiv_add]
  ring

/-- **Closed Binary Density Derivative Formula & Strict Positivity (`n = 2`)**. -/
theorem centralDensDeriv_rank_two {p : ℕ} (hp : 2 ≤ p) (b : Fin 2 → ℕ)
    (hsort : IsJordanSorted b) (hb : IsIncoherent b) :
    centralDensDeriv p b = (binaryGkSum p (b 0) (b 1) : ℚ) ∧
      1 ≤ binaryGkSum p (b 0) (b 1) ∧ (1 : ℚ) ≤ centralDensDeriv p b := by
  have hb01 : b 0 ≤ b 1 := hsort (by decide : (0 : Fin 2) ≤ 1)
  obtain ⟨hprev1, hw1⟩ := modPol_castSucc_pair p b
  have heq : centralDensDeriv p b = (binaryGkSum p (b 0) (b 1) : ℚ) := by
    rw [kudla_rapoport_centralDensDeriv_succ hp b hb, hw1, valWeight_pair, binaryGkSum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ b 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hprev1, coeff_altGeomPol, ite_eq_left (by omega),
      show (-1 : ℤ) ^ j * (-(p : ℤ)) ^ j = (p : ℤ) ^ j by
        rw [show -(p : ℤ) = (-1 : ℤ) * (p : ℤ) by ring, mul_pow, ← mul_assoc, ← pow_add,
          ← two_mul, Even.neg_one_pow ⟨j, two_mul j⟩, one_mul], Nat.cast_add]
  have hge1 : 1 ≤ binaryGkSum p (b 0) (b 1) := by
    rw [binaryGkSum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ (b 0)))]
    obtain ⟨t, ht⟩ := hb
    rw [valWeight_pair] at ht
    have hterm0 : 1 ≤ (p : ℤ) ^ 0 * (((b 0 : ℤ) + (b 1 : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ)) / 2) := by
      rw [pow_zero, one_mul, show (b 0 : ℤ) + (b 1 : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ) =
        2 * ((t : ℤ) + 1) by omega, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
      omega
    refine le_add_of_le_of_nonneg hterm0 (Finset.sum_nonneg fun j hj ↦ ?_)
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
    exact mul_nonneg (by positivity) (Int.ediv_nonneg (by omega) (by norm_num))
  exact ⟨heq, hge1, heq ▸ by exact_mod_cast hge1⟩

/-- **Arbitrary-Rank Quasi-Canonical Strict Positivity (`n + 2 ≥ 2`)**. -/
theorem centralDensDeriv_quasiCanonical_pos {p n : ℕ} (hp : 2 ≤ p)
    (b : Fin (n + 2) → ℕ) (hsort : IsJordanSorted b) (hb : IsIncoherent b)
    (hqc : IsQuasiCanonical b) :
    centralDensDeriv p b = (binaryGkSum p (b ⟨n, by omega⟩) (b ⟨n + 1, by omega⟩) : ℚ) ∧
      (1 : ℚ) ≤ centralDensDeriv p b := by
  induction n with
  | zero =>
    have h2 := centralDensDeriv_rank_two hp b hsort hb
    exact ⟨h2.1, h2.2.2⟩
  | succ m ih =>
    let bTail : Fin (m + 2) → ℕ := fun i ↦ b i.succ
    have hcons : b = Fin.cons 0 bTail := funext fun i ↦ Fin.cases (hqc 0 (by simp)) (fun _ ↦ rfl) i
    have hb_tail : IsIncoherent bTail := by rwa [IsIncoherent, ← valWeight_zero_cons, ← hcons]
    have hqc_tail : IsQuasiCanonical bTail := fun i hi ↦ hqc i.succ (by
      rw [Fin.val_succ]
      omega)
    rw [hcons, centralDensDeriv_zero_cons hp hb_tail]
    exact ih bTail (fun _ _ hij ↦ hsort (Fin.succ_le_succ_iff.mpr hij)) hb_tail hqc_tail

/-- **Closed Ternary Density Derivative Formula (`n = 3`)**. -/
theorem centralDensDeriv_rank_three {p : ℕ} (hp : 2 ≤ p) (b : Fin 3 → ℕ)
    (hsort : IsJordanSorted b) (hb : IsIncoherent b) :
    centralDensDeriv p b = (ternaryKrSum p (b 0) (b 1) (b 2) : ℚ) := by
  have hb01 : b 0 ≤ b 1 := hsort (by decide : (0 : Fin 3) ≤ 1)
  have hprev2 := modPol_rank_two_closed p (fun i : Fin 2 ↦ b i.castSucc)
    (isJordanSorted_castSucc hsort)
  have hc0 : b (Fin.castSucc (0 : Fin 2)) = b 0 := rfl
  have hc1 : b (Fin.castSucc (1 : Fin 2)) = b 1 := rfl
  rw [hc0, hc1] at hprev2
  have hw2 : valWeight (fun i : Fin 2 ↦ b i.castSucc) = b 0 + b 1 := (valWeight_pair _).trans rfl
  rw [kudla_rapoport_centralDensDeriv_succ hp b hb, hw2, hprev2, valWeight_triple, ternaryKrSum]
  congr 1
  simp_rw [binary_term_expand]
  have hterm : ∀ k ∈ Finset.range (b 0 + b 1 + 1),
      (∑ j ∈ Finset.range (b 0 + 1), ∑ m ∈ Finset.range (b 0 + b 1 - 2 * j + 1),
          Polynomial.C ((-1 : ℤ) ^ m * (p : ℤ) ^ j) * Polynomial.X ^ (j + m)).coeff k *
        (-(p : ℤ)) ^ k * ((((b 0 + b 1 + b 2 : ℕ) : ℤ) + 1 - 2 * (k : ℤ)) / 2) =
        ∑ j ∈ Finset.range (b 0 + 1), ∑ m ∈ Finset.range (b 0 + b 1 - 2 * j + 1),
          if j + m = k then (-1 : ℤ) ^ j * (p : ℤ) ^ (2 * j + m) *
            (((b 0 : ℤ) + (b 1 : ℤ) + (b 2 : ℤ) + 1 - 2 * ((j + m : ℕ) : ℤ)) / 2) else 0 :=
      fun k _ ↦ by
    simp only [coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hjm : j + m = k
    · subst hjm
      have hsign_pow : (-1 : ℤ) ^ m * (p : ℤ) ^ j * 1 * (-(p : ℤ)) ^ (j + m) =
          (-1 : ℤ) ^ j * (p : ℤ) ^ (2 * j + m) := by
        rw [mul_one, neg_eq_neg_one_mul (p : ℤ), mul_pow, pow_add (-1 : ℤ) j m,
          show (-1 : ℤ) ^ m * (p : ℤ) ^ j * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ m * (p : ℤ) ^ (j + m)) =
            (-1 : ℤ) ^ j * ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * ((p : ℤ) ^ j * (p : ℤ) ^ (j + m)) by
              ring, ← pow_add (-1 : ℤ), ← two_mul, Even.neg_one_pow ⟨m, two_mul m⟩, mul_one,
          ← pow_add (p : ℤ), show j + (j + m) = 2 * j + m by omega]
      rw [ite_eq_left rfl, ite_eq_left rfl, hsign_pow]
      push_cast
      rfl
    · rw [ite_eq_right (Ne.symm hjm), ite_eq_right hjm]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ite_eq_left (by omega : 2 * j ≤ b 0 + b 1), Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Finset.sum_eq_single (j + m) (fun _ _ hkj ↦ ite_eq_right hkj.symm)
    (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
  exact ite_eq_left rfl

/-! ### Ground Valuation Vectors, Improper-Intersection Sharpness, and Concrete Evaluations -/

/-- Ground nondegenerate incoherent binary Jordan valuation vector `![1, 2]`. -/
def groundBinIncoh : Fin 2 → ℕ := ![1, 2]

/-- Ground nondegenerate coherent binary Jordan valuation vector `![1, 1]`. -/
def groundBinCoh : Fin 2 → ℕ := ![1, 1]

/-- Ground unsorted binary valuation vector `![2, 1]`. -/
def groundUnsortedBin : Fin 2 → ℕ := ![2, 1]

/-- Ground quasi-canonical incoherent ternary Jordan valuation vector `![0, 1, 2]`. -/
def groundTerIncoh : Fin 3 → ℕ := ![0, 1, 2]

/-- Ground all-positive incoherent ternary Jordan valuation vector `![2, 2, 3]`. -/
def groundTerPos : Fin 3 → ℕ := ![2, 2, 3]

/-- Ground improper-intersection incoherent ternary Jordan valuation vector `![1, 1, 1]`. -/
def groundTerImproper : Fin 3 → ℕ := ![1, 1, 1]

/-- Ground all-positive incoherent quaternary Jordan valuation vector `![1, 1, 2, 3]`. -/
def groundQuatIncoh : Fin 4 → ℕ := ![1, 1, 2, 3]

private theorem isJordanSorted_of_adj {n : ℕ} {b : Fin (n + 1) → ℕ}
    (hadj : ∀ i : Fin n, b i.castSucc ≤ b i.succ) : IsJordanSorted b :=
  Fin.monotone_iff_le_succ.mpr hadj

private theorem isIncoherent_pair {b : Fin 2 → ℕ} {k : ℕ} (h : b 0 + b 1 = 2 * k + 1) :
    IsIncoherent b := ⟨k, (valWeight_pair b).trans h⟩

private theorem isIncoherent_triple {b : Fin 3 → ℕ} {k : ℕ} (h : b 0 + b 1 + b 2 = 2 * k + 1) :
    IsIncoherent b := ⟨k, (valWeight_triple b).trans h⟩

/-- **Kudla-Rapoport Improper-Intersection Negativity on `N_3`** at `b = ![1, 1, 1]`. -/
theorem centralDensDeriv_improper_ternary {p : ℕ} (hp : 3 ≤ p) :
    centralDensDeriv p groundTerImproper = 2 - (p : ℚ) * ((p : ℚ) - 1) ∧
      centralDensDeriv p groundTerImproper < 0 := by
  have heq : centralDensDeriv p groundTerImproper = 2 - (p : ℚ) * ((p : ℚ) - 1) := by
    rw [centralDensDeriv_rank_three (by omega) groundTerImproper
      (isJordanSorted_of_adj (by decide)) (isIncoherent_triple (k := 1) rfl)]
    unfold groundTerImproper ternaryKrSum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    ring
  refine ⟨heq, heq ▸ ?_⟩
  have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  nlinarith

/-- Closed ground evaluation at `(p = 3, n = 2)` on `groundBinIncoh = ![1, 2]`. -/
theorem ground_bin_incoh_eval :
    IsJordanSorted groundBinIncoh ∧ IsIncoherent groundBinIncoh ∧
      unimodFactor 3 2 = 32 / 27 ∧ centralDensDeriv 3 groundBinIncoh = 5 := by
  have hsort : IsJordanSorted groundBinIncoh := isJordanSorted_of_adj (by decide)
  have hincoh : IsIncoherent groundBinIncoh := isIncoherent_pair (k := 1) rfl
  have hunimod : unimodFactor 3 2 = 32 / 27 := by
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, unimodFactor_succ, unimodFactor_succ, unimodFactor]
    norm_num
  have hderiv : centralDensDeriv 3 groundBinIncoh = 5 := by
    rw [(centralDensDeriv_rank_two (by decide : 2 ≤ 3) groundBinIncoh hsort hincoh).1,
      groundBinIncoh, binaryGkSum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num
  exact ⟨hsort, hincoh, hunimod, hderiv⟩

/-- Closed ground evaluation at `(p = 3, n = 2)` on coherent `groundBinCoh = ![1, 1]`. -/
theorem ground_bin_coh_eval :
    IsJordanSorted groundBinCoh ∧ IsCoherent groundBinCoh ∧
      (jordanGram 3 groundBinCoh).det = 9 ∧
      (hermitianDensPol 3 groundBinCoh).eval 1 = 128 / 27 := by
  have hsort : IsJordanSorted groundBinCoh := isJordanSorted_of_adj (by decide)
  have hcoh : IsCoherent groundBinCoh := ⟨1, (valWeight_pair groundBinCoh).trans rfl⟩
  have hdet : (jordanGram 3 groundBinCoh).det = 9 := by
    rw [(jordanGram_transpose_and_det 3 groundBinCoh).2, valWeight_pair]
    norm_num [groundBinCoh]
  have heval : (hermitianDensPol 3 groundBinCoh).eval 1 = 128 / 27 := by
    rw [hermitianDensPol, Polynomial.eval_mul, unimodPol_eval_one, ground_bin_incoh_eval.2.2.1,
      modPol_rank_two_closed 3 groundBinCoh hsort, Polynomial.eval_map, Polynomial.eval₂_at_one,
      groundBinCoh]
    unfold altGeomPol
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_range_succ,
      Finset.sum_range_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_neg]
    norm_num
  exact ⟨hsort, hcoh, hdet, heval⟩

/-- Positive valuation-weight evaluation on `groundUnsortedBin = ![2, 1]`. -/
theorem ground_unsorted_bin_weight :
    valWeight groundUnsortedBin = 3 ∧ IsIncoherent groundUnsortedBin ∧
      localSign groundUnsortedBin = -1 := by
  have hincoh : IsIncoherent groundUnsortedBin := isIncoherent_pair (k := 1) rfl
  exact ⟨(valWeight_pair groundUnsortedBin).trans rfl, hincoh, localSign_of_isIncoherent hincoh⟩

/-- Closed ground evaluation at `(p = 5, n = 3)` on `groundTerIncoh = ![0, 1, 2]`. -/
theorem ground_ter_incoh_eval :
    IsJordanSorted groundTerIncoh ∧ IsIncoherent groundTerIncoh ∧
      IsQuasiCanonical groundTerIncoh ∧ centralDensDeriv 5 groundTerIncoh = 7 := by
  have hsort : IsJordanSorted groundTerIncoh := isJordanSorted_of_adj (by decide)
  have hincoh : IsIncoherent groundTerIncoh := isIncoherent_triple (k := 1) rfl
  have hqc : IsQuasiCanonical groundTerIncoh := by
    intro i hi
    fin_cases i
    · rfl
    · simp at hi
    · simp at hi
  have hderiv : centralDensDeriv 5 groundTerIncoh = 7 := by
    rw [(centralDensDeriv_quasiCanonical_pos (by decide : 2 ≤ 5) groundTerIncoh hsort hincoh hqc).1,
      show groundTerIncoh ⟨1, by omega⟩ = 1 from rfl,
      show groundTerIncoh ⟨2, by omega⟩ = 2 from rfl, binaryGkSum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  exact ⟨hsort, hincoh, hqc, hderiv⟩

/-- Closed ground evaluation at `(p = 5, n = 3)` on all-positive `groundTerPos = ![2, 2, 3]`. -/
theorem ground_ter_pos_eval :
    IsJordanSorted groundTerPos ∧ IsIncoherent groundTerPos ∧
      unimodFactor 5 3 = 18144 / 15625 ∧ centralDensDeriv 5 groundTerPos = 494 := by
  have hsort : IsJordanSorted groundTerPos := isJordanSorted_of_adj (by decide)
  have hincoh : IsIncoherent groundTerPos := isIncoherent_triple (k := 3) rfl
  have hunimod : unimodFactor 5 3 = 18144 / 15625 := by
    rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, unimodFactor_succ, unimodFactor_succ,
      unimodFactor_succ, unimodFactor]
    norm_num
  have hderiv : centralDensDeriv 5 groundTerPos = 494 := by
    rw [centralDensDeriv_rank_three (by decide : 2 ≤ 5) groundTerPos hsort hincoh, groundTerPos,
      ternaryKrSum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  exact ⟨hsort, hincoh, hunimod, hderiv⟩

/-- Closed ground evaluation at `(p = 3, n = 3)` on improper `groundTerImproper = ![1, 1, 1]`. -/
theorem ground_ter_improper_eval :
    IsJordanSorted groundTerImproper ∧ IsIncoherent groundTerImproper ∧
      (jordanGram 3 groundTerImproper).det = 27 ∧ centralDensDeriv 3 groundTerImproper = -4 := by
  have hdet : (jordanGram 3 groundTerImproper).det = 27 := by
    rw [(jordanGram_transpose_and_det 3 groundTerImproper).2, valWeight_triple]
    norm_num [groundTerImproper]
  have hderiv : centralDensDeriv 3 groundTerImproper = -4 := by
    rw [(centralDensDeriv_improper_ternary (by decide : 3 ≤ 3)).1]
    norm_num
  exact ⟨isJordanSorted_of_adj (by decide), isIncoherent_triple (k := 1) rfl, hdet, hderiv⟩

/-- Closed ground evaluation at `(p = 7, n = 4)` on quaternary `groundQuatIncoh = ![1, 1, 2, 3]`. -/
theorem ground_quat_incoh_eval :
    IsJordanSorted groundQuatIncoh ∧ IsIncoherent groundQuatIncoh ∧
      unimodFactor 7 4 = 317030400 / 282475249 ∧ centralDensDeriv 7 groundQuatIncoh = 24672 := by
  have hsort : IsJordanSorted groundQuatIncoh := isJordanSorted_of_adj (by decide)
  have hw4 : valWeight groundQuatIncoh = 7 := by
    rw [valWeight_succ, valWeight_triple]
    rfl
  have hincoh : IsIncoherent groundQuatIncoh := ⟨3, hw4⟩
  have hunimod : unimodFactor 7 4 = 317030400 / 282475249 := by
    rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl, unimodFactor_succ, unimodFactor_succ,
      unimodFactor_succ, unimodFactor_succ, unimodFactor]
    norm_num
  have hw3 : valWeight (fun i : Fin 3 ↦ groundQuatIncoh i.castSucc) = 4 :=
    (valWeight_triple _).trans rfl
  have hprev3 : modPol 7 (fun i : Fin 3 ↦ groundQuatIncoh i.castSucc) =
      1 - Polynomial.C 43 * Polynomial.X + Polynomial.C 92 * Polynomial.X ^ 2 -
        Polynomial.C 43 * Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [modPol_rank_three_closed 7 (fun i : Fin 3 ↦ groundQuatIncoh i.castSucc)
      (isJordanSorted_castSucc hsort), hw3,
      show groundQuatIncoh (Fin.castSucc (0 : Fin 3)) = 1 from rfl,
      show groundQuatIncoh (Fin.castSucc (1 : Fin 3)) = 1 from rfl]
    unfold altGeomPol
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.C_eq_intCast]
    ring
  have hderiv : centralDensDeriv 7 groundQuatIncoh = 24672 := by
    rw [kudla_rapoport_centralDensDeriv_succ (by decide : 2 ≤ 7) groundQuatIncoh hincoh,
      hw4, hprev3, hw3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.coeff_sub,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    norm_num
  exact ⟨hsort, hincoh, hunimod, hderiv⟩

/-- Sharpness counterexample for `IsJordanSorted`: `groundUnsortedBin = ![2, 1]` is not sorted. -/
theorem not_isJordanSorted_groundUnsortedBin : ¬ IsJordanSorted groundUnsortedBin := by
  intro h
  have h01 := h (by decide : (0 : Fin 2) ≤ 1)
  change (2 : ℕ) ≤ 1 at h01
  omega

/-- Sharpness counterexample for `IsIncoherent`: `groundBinCoh = ![1, 1]` is not incoherent. -/
theorem not_isIncoherent_groundBinCoh : ¬ IsIncoherent groundBinCoh :=
  fun h ↦ (coherent_incoherent_partition groundBinCoh).2 ⟨ground_bin_coh_eval.2.1, h⟩

/-- Sharpness counterexample for `IsCoherent`: `groundBinIncoh = ![1, 2]` is not coherent. -/
theorem not_isCoherent_groundBinIncoh : ¬ IsCoherent groundBinIncoh :=
  fun h ↦ (coherent_incoherent_partition groundBinIncoh).2 ⟨h, ground_bin_incoh_eval.2.1⟩

/-- Sharpness counterexample for `IsQuasiCanonical`: `groundTerImproper = ![1, 1, 1]` fails at `0`.
-/
theorem not_isQuasiCanonical_groundTerImproper : ¬ IsQuasiCanonical groundTerImproper := by
  intro h
  have h0 := h 0 (by decide)
  change (1 : ℕ) = 0 at h0
  omega

end AlgebraicGeometry.ArakelovGeometry.HermitianDensPol

end
