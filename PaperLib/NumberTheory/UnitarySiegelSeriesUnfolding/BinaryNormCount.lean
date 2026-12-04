module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.SiegelPolyCombinatorics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# DVR `2 × 2` Hermite Normal Form and Inert Norm Congruence Counting

This module establishes the `2 × 2` Hermite normal form classification over a discrete valuation
ring, rank-two diagonal and residue-rank helper identities for unramified quadratic étale data,
divisibility subgroup cardinalities in quotient rings `O / (ϖ^m)` and `O_E / (ϖ^m)`, and the
Hensel-lifted exact count of solutions to the inert quadratic norm congruence
`Nm(a) ≡ u₀ (mod ϖ^k)` in `O_E / (ϖ^m)`.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-! ### Section 1: Generic DVR `2 × 2` Hermite Normal Form and Rank-Two Helpers -/

section DVRHermiteNormalForm

/-- Every nonzero element of a discrete valuation ring factors as a unit times a power of a
uniformizer. -/
theorem exists_unit_mul_pow_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) {x : R} (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : Rˣ), x = (u : R) * π ^ k := by
  set k : ℕ := (IsDiscreteValuationRing.addVal R x).toNat
  have hk : (k : ENat) = IsDiscreteValuationRing.addVal R x :=
    ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hx)
  have hpow : IsDiscreteValuationRing.addVal R (π ^ k) = k := by
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hπ,
      nsmul_one]
  rcases IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (show IsDiscreteValuationRing.addVal R (π ^ k) ≤ IsDiscreteValuationRing.addVal R x by
        rw [hpow, hk]) with ⟨c, hc⟩
  rcases IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      (show IsDiscreteValuationRing.addVal R x ≤ IsDiscreteValuationRing.addVal R (π ^ k) by
        rw [hpow, hk]) with ⟨d, hd⟩
  have hcd : c * d = 1 := mul_left_cancel₀ (pow_ne_zero k hπ.ne_zero)
    (by rw [mul_one, ← mul_assoc, ← hc, ← hd])
  exact ⟨k, ⟨c, d, hcd, mul_comm c d ▸ hcd⟩, by rw [hc, mul_comm]⟩

private theorem dvr_dvd_or_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (x y : R) :
    x ∣ y ∨ y ∣ x := by
  by_cases hx : x = 0
  · exact Or.inr (hx ▸ dvd_zero y)
  by_cases hy : y = 0
  · exact Or.inl (hy ▸ dvd_zero x)
  rcases exists_unit_mul_pow_dvr hπ hx with ⟨kx, ux, rfl⟩
  rcases exists_unit_mul_pow_dvr hπ hy with ⟨ky, uy, rfl⟩
  rcases le_total kx ky with hle | hle
  · refine Or.inl ⟨((ux⁻¹ : Rˣ) : R) * (uy : R) * π ^ (ky - kx), ?_⟩
    calc (uy : R) * π ^ ky
          = (ux : R) * ((ux⁻¹ : Rˣ) : R) * (uy : R) * (π ^ kx * π ^ (ky - kx)) := by
          rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le hle]
      _ = (ux : R) * π ^ kx * (((ux⁻¹ : Rˣ) : R) * (uy : R) * π ^ (ky - kx)) := by ring
  · refine Or.inr ⟨((uy⁻¹ : Rˣ) : R) * (ux : R) * π ^ (kx - ky), ?_⟩
    calc (ux : R) * π ^ kx
          = (uy : R) * ((uy⁻¹ : Rˣ) : R) * (ux : R) * (π ^ ky * π ^ (kx - ky)) := by
          rw [Units.mul_inv, one_mul, ← pow_add, Nat.add_sub_of_le hle]
      _ = (uy : R) * π ^ ky * (((uy⁻¹ : Rˣ) : R) * (ux : R) * π ^ (kx - ky)) := by ring

private theorem unit_mul_pow_eq_pow_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) {u : R} (hu : IsUnit u)
    {k₁ k₂ : ℕ} (h : u * π ^ k₁ = π ^ k₂) : k₁ = k₂ ∧ u = 1 := by
  rcases hu with ⟨u, rfl⟩
  have hv := congrArg (IsDiscreteValuationRing.addVal R) h
  rw [AddValuation.map_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit u, zero_add,
    IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_pow,
    IsDiscreteValuationRing.addVal_uniformizer hπ, nsmul_one, nsmul_one] at hv
  have hk : k₁ = k₂ := Nat.cast_injective hv
  subst hk
  exact ⟨rfl, mul_right_cancel₀ (pow_ne_zero k₁ hπ.ne_zero) (by simpa using h)⟩

/-- Upper-triangular `2 × 2` Hermite normal form matrix `!![π^c, x; 0, π^d]`. -/
@[expose] def hnf2 {R : Type*} [CommRing R] (π : R) (c d : ℕ) (x : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![π ^ c, x; 0, π ^ d]

/-- The determinant of the `2 × 2` Hermite normal form matrix `hnf2 π c d x` is `π ^ c * π ^ d`. -/
theorem hnf2_det {R : Type*} [CommRing R] (π : R) (c d : ℕ) (x : R) :
    (hnf2 π c d x).det = π ^ c * π ^ d := by
  simp [hnf2, Matrix.det_fin_two]

/-- Every nonsingular `2 × 2` matrix over a discrete valuation ring is left-equivalent under
`GL₂(R)` to an upper-triangular Hermite normal form matrix `hnf2 π c d x`. -/
theorem exists_gl_mul_hnf2 {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π)
    {G : Matrix (Fin 2) (Fin 2) R} (hG : G.det ≠ 0) :
    ∃ (u : GL (Fin 2) R) (c d : ℕ) (x : R), u.val * G = hnf2 π c d x := by
  have hstep1 : ∃ u₁ : GL (Fin 2) R, (u₁.val * G) 1 0 = 0 := by
    rcases dvr_dvd_or_dvd hπ (G 0 0) (G 1 0) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨⟨!![1, 0; -t, 1], !![1, 0; t, 1], ?_, ?_⟩, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, ht]; ring
    · refine ⟨⟨!![0, 1; 1, -t], !![t, 1; 1, 0], ?_, ?_⟩, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, ht]; ring
  rcases hstep1 with ⟨u₁, h10⟩
  set M := u₁.val * G
  have hdetM : M.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (Matrix.isUnit_det_of_invertible u₁.val).ne_zero hG
  have hdet_eq : M.det = M 0 0 * M 1 1 := by
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
  have h00 : M 0 0 ≠ 0 := left_ne_zero_of_mul (hdet_eq ▸ hdetM)
  have h11 : M 1 1 ≠ 0 := right_ne_zero_of_mul (hdet_eq ▸ hdetM)
  rcases exists_unit_mul_pow_dvr hπ h00 with ⟨c, w₁, hw₁⟩
  rcases exists_unit_mul_pow_dvr hπ h11 with ⟨d, w₂, hw₂⟩
  let u₂ : GL (Fin 2) R :=
    ⟨!![((w₁⁻¹ : Rˣ) : R), 0; 0, ((w₂⁻¹ : Rˣ) : R)],
     !![(w₁ : R), 0; 0, (w₂ : R)],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨u₂ * u₁, c, d, ((w₁⁻¹ : Rˣ) : R) * M 0 1, ?_⟩
  rw [Units.val_mul, Matrix.mul_assoc]
  change u₂.val * M = _
  ext i j
  fin_cases i <;> fin_cases j
  · simp [u₂, hnf2, Matrix.mul_apply, Fin.sum_univ_two, hw₁, ← mul_assoc]
  · simp [u₂, hnf2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [u₂, hnf2, Matrix.mul_apply, Fin.sum_univ_two, h10]
  · simp [u₂, hnf2, Matrix.mul_apply, Fin.sum_univ_two, hw₂, ← mul_assoc]

/-- Two `2 × 2` Hermite normal form matrices over a discrete valuation ring lie in the same left
`GL₂(R)`-orbit if and only if their diagonal exponents match and their off-diagonal entries are
congruent modulo `π ^ d₁`. -/
theorem gl_mul_hnf2_eq_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π)
    {c₁ d₁ c₂ d₂ : ℕ} {x₁ x₂ : R} :
    (∃ u : GL (Fin 2) R, u.val * hnf2 π c₁ d₁ x₁ = hnf2 π c₂ d₂ x₂) ↔
      c₁ = c₂ ∧ d₁ = d₂ ∧ π ^ d₁ ∣ (x₂ - x₁) := by
  constructor
  · rintro ⟨u, hu⟩
    have hu10 : u.val 1 0 = 0 := by
      simpa [hnf2, Matrix.mul_apply, Fin.sum_univ_two, hπ.ne_zero] using congrFun (congrFun hu 1) 0
    have hdetu : IsUnit (u.val 0 0 * u.val 1 1) := by
      have h := Matrix.isUnit_det_of_invertible u.val
      rwa [Matrix.det_fin_two, hu10, mul_zero, sub_zero] at h
    have hu00 : IsUnit (u.val 0 0) := isUnit_of_mul_isUnit_left hdetu
    have hu11 : IsUnit (u.val 1 1) := isUnit_of_mul_isUnit_right hdetu
    have h00 : u.val 0 0 * π ^ c₁ = π ^ c₂ := by
      simpa [hnf2, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hu 0) 0
    obtain ⟨hc, hu00_eq⟩ := unit_mul_pow_eq_pow_dvr hπ hu00 h00
    have h11 : u.val 1 1 * π ^ d₁ = π ^ d₂ := by
      simpa [hnf2, Matrix.mul_apply, Fin.sum_univ_two, hu10] using congrFun (congrFun hu 1) 1
    obtain ⟨hd, _⟩ := unit_mul_pow_eq_pow_dvr hπ hu11 h11
    have h01 : x₁ + u.val 0 1 * π ^ d₁ = x₂ := by
      simpa [hnf2, Matrix.mul_apply, Fin.sum_univ_two, hu00_eq] using congrFun (congrFun hu 0) 1
    exact ⟨hc, hd, ⟨u.val 0 1, by linear_combination -h01⟩⟩
  · rintro ⟨rfl, rfl, ⟨k, hk⟩⟩
    refine ⟨⟨!![1, k; 0, 1], !![1, -k; 0, 1], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [hnf2, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -hk

/-- Left multiplication by an element of `GL_n(O_E)` preserves the row-space range modulo `ϖ^e`. -/
theorem range_mul_gl_eq (U : UnramifiedQuadEtale O F O_E E) {n e : ℕ}
    (u : GL (Fin n) O_E) (G : Matrix (Fin n) (Fin n) O_E) :
    LinearMap.range ((u.val * G).map (QuotOE.mk U e))ᵀ.mulVecLin =
      LinearMap.range (G.map (QuotOE.mk U e))ᵀ.mulVecLin := by
  have h1 : u.inv.map (QuotOE.mk U e) * u.val.map (QuotOE.mk U e) = 1 := by
    rw [← Matrix.map_mul, u.inv_val, Matrix.map_one _ (map_zero _) (map_one _)]
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨(u.val.map (QuotOE.mk U e))ᵀ.mulVec w, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨(u.inv.map (QuotOE.mk U e))ᵀ.mulVec w, ?_⟩⟩
  · rw [← hw, Matrix.map_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec]
  · rw [Matrix.map_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one, hw]

/-- Left cancellation of `algebraMap O O_E (U.ϖ ^ k)` in `O_E`. -/
theorem mul_pow_varpi_cancel_OE (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) {x y : O_E}
    (h : algebraMap O O_E (U.ϖ ^ k) * x = algebraMap O O_E (U.ϖ ^ k) * y) : x = y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    exact ih (U.mul_varpi_cancel_OE (by simpa [pow_succ', map_mul, mul_assoc] using h))

/-- Rewrites a `2 × 2` diagonal matrix `Matrix.diagonal ![x, y]` in `if`-branch form. -/
theorem diag2_eq_fun {R : Type*} [Zero R] (x y : R) :
    Matrix.diagonal ![x, y] = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then x else y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `2 × 2` diagonal matrix with entries from `O` is Hermitian over `O_E`. -/
theorem diag2_isHermitian (U : UnramifiedQuadEtale O F O_E E) (a b : O) :
    (Matrix.diagonal ![algebraMap O O_E a, algebraMap O O_E b]).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [U.star_algebraMap_O_OE]

/-- The Hermitian determinant valuation of `diag(ϖ^a, ϖ^b)` is `a + b`. -/
theorem diag2_hermDetVal (U : UnramifiedQuadEtale O F O_E E) (a b : ℕ) :
    hermDetVal U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]) =
      a + b := by
  have h := hermDetVal_diagonal_pow U (fun i : Fin 2 ↦ if i = 0 then a else b)
  rw [Fin.sum_univ_two] at h
  have heq : (Matrix.diagonal fun i : Fin 2 ↦ algebraMap O O_E (U.ϖ ^ if i = 0 then a else b)) =
      Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [heq] at h
  simpa using h

/-- The integral Hermitian determinant of `diag(ϖ^a, ϖ^b)` is nonzero. -/
theorem diag2_hermDetInt_ne (U : UnramifiedQuadEtale O F O_E E) (a b : ℕ) :
    hermDetInt U (Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)]) ≠
      0 := by
  have h := hermDetInt_diagonal U (fun i : Fin 2 ↦ if i = 0 then U.ϖ ^ a else U.ϖ ^ b)
  rw [Fin.prod_univ_two] at h
  have heq : (Matrix.diagonal fun i : Fin 2 ↦
      algebraMap O O_E (if i = 0 then U.ϖ ^ a else U.ϖ ^ b)) =
      Matrix.diagonal ![algebraMap O O_E (U.ϖ ^ a), algebraMap O O_E (U.ϖ ^ b)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← heq, h]
  exact mul_ne_zero (pow_ne_zero a U.hϖ.ne_zero) (pow_ne_zero b U.hϖ.ne_zero)

/-- Characterization of the modulo-`ϖ` residue rank `denomExpQuot` of a nondegenerate `2 × 2`
integral Hermitian matrix `B'`: it is at most `2`, equals `2` iff `hermDetVal U B' = 0`, and
equals `0` iff every entry of `B'` is divisible by `ϖ`. -/
theorem denomExpQuot_two_cases (U : UnramifiedQuadEtale O F O_E E)
    {B' : Matrix (Fin 2) (Fin 2) O_E} (hB' : B'.IsHermitian) (hdet' : B'.det ≠ 0) :
    denomExpQuot U (B'.map (QuotOE.mk U 1)) ≤ 2 ∧
    (denomExpQuot U (B'.map (QuotOE.mk U 1)) = 2 ↔ hermDetVal U B' = 0) ∧
    (denomExpQuot U (B'.map (QuotOE.mk U 1)) = 0 ↔
      ∀ i j : Fin 2, algebraMap O O_E U.ϖ ∣ B' i j) := by
  obtain ⟨hle, _, h2⟩ := denomExpQuot_one_bounds U hB' hdet'
  refine ⟨hle, h2.trans (hermDetVal_eq_zero_iff_isUnit U hB' hdet').symm, ?_⟩
  let R : HermQuot U 1 2 :=
    ⟨B'.map (QuotOE.mk U 1), (mem_hermQuotAddSubgroup U 1 2 _).mpr (by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
      exact congrArg (QuotOE.mk U 1) (congrFun (congrFun hB' i) j))⟩
  rw [show denomExpQuot U (B'.map (QuotOE.mk U 1)) = denomExpQuot U R.1 from rfl,
    denomExpQuot_eq_zero_iff U R]
  constructor
  · intro h0 i j
    have hij := congrFun (congrFun h0 i) j
    change Ideal.Quotient.mk _ (B' i j) = 0 at hij
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at hij
    exact hij
  · intro hdvd
    ext i j
    change Ideal.Quotient.mk _ (B' i j) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton]
    exact hdvd i j

/-- Explicit evaluation of the rank-two Euler product factor
`∏ j ∈ Ico 2 (4 - r), (1 - (ε q)^j X)` for `r ≤ 2`. -/
theorem eulerFactor_two (U : UnramifiedQuadEtale O F O_E E) (r : ℕ) (hr : r ≤ 2) :
    (∏ j ∈ Finset.Ico 2 (2 * 2 - r),
      (1 - Polynomial.C (((U.quadSign : ℤ) * (U.resCard : ℤ)) ^ j) * Polynomial.X)) =
      if r = 2 then 1
      else if r = 1 then 1 - Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X
      else (1 - Polynomial.C ((U.resCard : ℤ) ^ 2) * Polynomial.X) *
        (1 - Polynomial.C ((U.quadSign : ℤ) * (U.resCard : ℤ) ^ 3) * Polynomial.X) := by
  have hε2 : (U.quadSign : ℤ) ^ 2 = 1 := by rcases U.quadSign_eq with h | h <;> simp [h]
  have hε3 : (U.quadSign : ℤ) ^ 3 = U.quadSign := by rcases U.quadSign_eq with h | h <;> simp [h]
  interval_cases r
  · rw [show Finset.Ico 2 (2 * 2 - 0) = {2, 3} by decide,
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    simp [mul_pow, hε2, hε3]
  · rw [show Finset.Ico 2 (2 * 2 - 1) = {2} by decide, Finset.prod_singleton]
    simp [mul_pow, hε2]
  · rw [show Finset.Ico 2 (2 * 2 - 2) = ∅ by decide, Finset.prod_empty]
    simp

/-- The number of elements of `O / (ϖ^m)` divisible by `ϖ^k` (`k ≤ m`) is `q ^ (m - k)`. -/
theorem card_quotO_dvd (U : UnramifiedQuadEtale O F O_E E) {k m : ℕ} (hkm : k ≤ m) :
    Nat.card { x : QuotO U m // ∃ a : O, QuotO.mk U m (U.ϖ ^ k * a) = x } =
      U.resCard ^ (m - k) := by
  let f : QuotO U (m - k) → { x : QuotO U m // ∃ a : O, QuotO.mk U m (U.ϖ ^ k * a) = x } :=
    fun y ↦ Quotient.liftOn' y
      (fun a ↦ ⟨QuotO.mk U m (U.ϖ ^ k * a), ⟨a, rfl⟩⟩)
      (fun a b hab ↦ Subtype.ext (by
        rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
        apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
        refine ⟨c, ?_⟩
        calc U.ϖ ^ k * a - U.ϖ ^ k * b = U.ϖ ^ k * (a - b) := by ring
          _ = U.ϖ ^ k * (U.ϖ ^ (m - k) * c) := by rw [hc]
          _ = U.ϖ ^ m * c := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]))
  have hbij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun ⟨x, a, ha⟩ ↦ ⟨QuotO.mk U (m - k) a, Subtype.ext ha⟩⟩
    revert heq
    refine Quotient.inductionOn₂' y₁ y₂ fun a b h ↦ ?_
    have h1 : QuotO.mk U m (U.ϖ ^ k * a) = QuotO.mk U m (U.ϖ ^ k * b) := congrArg Subtype.val h
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨c, hc⟩
    apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
    refine ⟨c, mul_left_cancel₀ (pow_ne_zero k U.hϖ.ne_zero) ?_⟩
    calc U.ϖ ^ k * (a - b) = U.ϖ ^ k * a - U.ϖ ^ k * b := by ring
      _ = U.ϖ ^ m * c := hc
      _ = U.ϖ ^ k * (U.ϖ ^ (m - k) * c) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), QuotO.card]

/-- The number of elements of `O_E / (ϖ^m)` divisible by `ϖ^k` (`k ≤ m`) is `q ^ (2 * (m - k))`. -/
theorem card_quotOE_dvd (U : UnramifiedQuadEtale O F O_E E) {k m : ℕ} (hkm : k ≤ m) :
    Nat.card { x : QuotOE U m // ∃ a : O_E, QuotOE.mk U m (algebraMap O O_E (U.ϖ ^ k) * a) = x } =
      U.resCard ^ (2 * (m - k)) := by
  let f : QuotOE U (m - k) →
      { x : QuotOE U m // ∃ a : O_E, QuotOE.mk U m (algebraMap O O_E (U.ϖ ^ k) * a) = x } :=
    fun y ↦ Quotient.liftOn' y
      (fun a ↦ ⟨QuotOE.mk U m (algebraMap O O_E (U.ϖ ^ k) * a), ⟨a, rfl⟩⟩)
      (fun a b hab ↦ Subtype.ext (by
        rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
        apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
        refine ⟨c, ?_⟩
        calc algebraMap O O_E (U.ϖ ^ k) * a - algebraMap O O_E (U.ϖ ^ k) * b
              = algebraMap O O_E (U.ϖ ^ k) * (a - b) := by ring
          _ = algebraMap O O_E (U.ϖ ^ k) * (algebraMap O O_E (U.ϖ ^ (m - k)) * c) := by rw [hc]
          _ = algebraMap O O_E (U.ϖ ^ m) * c := by
                rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hkm]))
  have hbij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun ⟨x, a, ha⟩ ↦ ⟨QuotOE.mk U (m - k) a, Subtype.ext ha⟩⟩
    revert heq
    refine Quotient.inductionOn₂' y₁ y₂ fun a b h ↦ ?_
    have h1 : QuotOE.mk U m (algebraMap O O_E (U.ϖ ^ k) * a) =
        QuotOE.mk U m (algebraMap O O_E (U.ϖ ^ k) * b) := congrArg Subtype.val h
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨c, hc⟩
    apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
    refine ⟨c, mul_pow_varpi_cancel_OE U k ?_⟩
    calc algebraMap O O_E (U.ϖ ^ k) * (a - b)
          = algebraMap O O_E (U.ϖ ^ k) * a - algebraMap O O_E (U.ϖ ^ k) * b := by ring
      _ = algebraMap O O_E (U.ϖ ^ m) * c := hc
      _ = algebraMap O O_E (U.ϖ ^ k) * (algebraMap O O_E (U.ϖ ^ (m - k)) * c) := by
            rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hkm]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), QuotOE.card]

end DVRHermiteNormalForm

/-! ### Section 2: Inert Norm Congruence Counting and Determinant Factorization -/

section InertNormCount

/-- In the inert case (`U.quadSign = -1`), for any `k ≥ 1` and unit `u₀ ∈ Oˣ`, the number of
solutions `y ∈ O_E / (ϖ^k)` to `Nm(a) ≡ u₀ (mod ϖ^k)` equals `(q + 1) * q ^ (k - 1)`. -/
theorem card_inert_norm_mod_pow_eq (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) :
    ∀ k : ℕ, 1 ≤ k → ∀ u₀ : Oˣ,
      Nat.card { y : QuotOE U k //
        ∀ a : O_E, QuotOE.mk U k a = y → U.ϖ ^ k ∣ (U.quadNormInt a - (u₀ : O)) } =
        (U.resCard + 1) * U.resCard ^ (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro u₀
    cases k with
    | zero =>
      -- Base case k = 1 via `U.inert_card_resNorm_fiber`
      let _ : IsDomain O_E := U.inert_isDomain hinert
      let _ : IsDiscreteValuationRing O_E := U.inert_dvr hinert
      have _ : (Ideal.span {U.ϖ}).IsMaximal :=
        U.hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
      have _ : (Ideal.span {algebraMap O O_E U.ϖ}).IsMaximal :=
        (U.inert_irr hinert).maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O_E
      let _ : Field (O ⧸ Ideal.span {U.ϖ}) := Ideal.Quotient.field _
      let _ : Field (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ}) := Ideal.Quotient.field _
      obtain ⟨f, hf_mk, _, hf_card⟩ := U.inert_card_resNorm_fiber hinert
      let uq : (O ⧸ Ideal.span {U.ϖ})ˣ := Units.map (Ideal.Quotient.mk _).toMonoidHom u₀
      let S₁ := { y : QuotOE U 1 //
        ∀ a : O_E, QuotOE.mk U 1 a = y → U.ϖ ^ 1 ∣ (U.quadNormInt a - (u₀ : O)) }
      let S₂ := { y : (O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ})ˣ // f y = uq }
      let toS₂ : S₁ → S₂ := fun ⟨y, hy⟩ ↦ by
        let a := (Ideal.Quotient.mk_surjective y).choose
        have ha : QuotOE.mk U 1 a = y := (Ideal.Quotient.mk_surjective y).choose_spec
        have hdvd := hy a ha
        have hu_norm : IsUnit (U.quadNormInt a) := by
          rcases hdvd with ⟨c, hc⟩
          have hq : Ideal.Quotient.mk (Ideal.span {U.ϖ}) (U.quadNormInt a) =
              Ideal.Quotient.mk (Ideal.span {U.ϖ}) (u₀ : O) :=
            Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, by simpa using hc⟩)
          by_contra hnu
          have hmem : U.quadNormInt a ∈ Ideal.span {U.ϖ} :=
            U.hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu
          have h0 : Ideal.Quotient.mk (Ideal.span {U.ϖ}) (u₀ : O) = 0 := by
            rw [← hq, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
          have h1 : (uq : O ⧸ Ideal.span {U.ϖ}) = 0 := h0
          exact uq.ne_zero h1
        have hu_a : IsUnit a :=
          isUnit_of_mul_isUnit_left
            (U.algebraMap_O_OE_quadNormInt a ▸ hu_norm.map (algebraMap O O_E))
        let au : O_Eˣ := hu_a.unit
        have hau : (au : O_E) = a := hu_a.unit_spec
        refine ⟨Units.map (Ideal.Quotient.mk _).toMonoidHom au, Units.ext ?_⟩
        rw [hf_mk au, hau]
        rcases hdvd with ⟨c, hc⟩
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, by simpa using hc⟩)
      have hbij : Function.Bijective toS₂ := by
        refine ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · dsimp only
          have h1 := congrArg (fun z : S₂ ↦ (z.1 : O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ})) heq
          dsimp only [toS₂] at h1
          have hspec₁ := (Ideal.Quotient.mk_surjective y₁).choose_spec
          have hspec₂ := (Ideal.Quotient.mk_surjective y₂).choose_spec
          set a₁ := (Ideal.Quotient.mk_surjective y₁).choose
          set a₂ := (Ideal.Quotient.mk_surjective y₂).choose
          have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap O O_E U.ϖ}) a₁ =
              Ideal.Quotient.mk (Ideal.span {algebraMap O O_E U.ϖ}) a₂ := by
            simpa using h1
          rw [← hspec₁, ← hspec₂]
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk) with ⟨c, hc⟩
          exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, by simpa using hc⟩)
        · obtain ⟨a, ha⟩ :=
            Ideal.Quotient.mk_surjective (y : O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ})
          have ha_unit : IsUnit a := by
            by_contra hnu
            have hmem : a ∈ Ideal.span {algebraMap O O_E U.ϖ} :=
              (U.inert_irr hinert).maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu
            have h0 : (y : O_E ⧸ Ideal.span {algebraMap O O_E U.ϖ}) = 0 := by
              rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
            exact y.ne_zero h0
          let au : O_Eˣ := ha_unit.unit
          have hau : (au : O_E) = a := ha_unit.unit_spec
          have hy_eq : Units.map (Ideal.Quotient.mk _).toMonoidHom au = y :=
            Units.ext (by simp [hau, ha])
          have hnorm_a : U.ϖ ^ 1 ∣ (U.quadNormInt a - (u₀ : O)) := by
            have h1 : Ideal.Quotient.mk (Ideal.span {U.ϖ}) (U.quadNormInt a) =
                Ideal.Quotient.mk (Ideal.span {U.ϖ}) (u₀ : O) := by
              rw [← hau, ← hf_mk au, hy_eq, hy]; rfl
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨c, hc⟩
            exact ⟨c, by simpa using hc⟩
          have hvalid : ∀ a' : O_E, QuotOE.mk U 1 a' = QuotOE.mk U 1 a →
              U.ϖ ^ 1 ∣ (U.quadNormInt a' - (u₀ : O)) := fun a' ha' ↦ by
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha') with ⟨z, hz⟩
            have ha'eq : a' = a + algebraMap O O_E U.ϖ * z := by
              rw [pow_one] at hz; linear_combination hz
            have hdiff : U.quadNormInt a' - U.quadNormInt a =
                U.ϖ * (U.quadTraceInt (star a * z) + U.ϖ * U.quadNormInt z) := by
              apply U.algebraMap_O_OE_inj
              simp only [map_sub, map_mul, map_add, U.algebraMap_O_OE_quadNormInt,
                U.algebraMap_O_OE_quadTraceInt, ha'eq, star_add, star_mul, star_star,
                U.star_algebraMap_O_OE]
              ring
            rcases hnorm_a with ⟨c, hc⟩
            refine ⟨U.quadTraceInt (star a * z) + U.ϖ * U.quadNormInt z + c, ?_⟩
            rw [pow_one] at hc ⊢; linear_combination hdiff + hc
          refine ⟨⟨QuotOE.mk U 1 a, hvalid⟩, Subtype.ext (Units.ext ?_)⟩
          dsimp only [toS₂]
          set a' := (Ideal.Quotient.mk_surjective (QuotOE.mk U 1 a)).choose
          have ha' : QuotOE.mk U 1 a' = QuotOE.mk U 1 a :=
            (Ideal.Quotient.mk_surjective (QuotOE.mk U 1 a)).choose_spec
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha') with ⟨z, hz⟩
          have hmk : Ideal.Quotient.mk (Ideal.span {algebraMap O O_E U.ϖ}) a' =
              Ideal.Quotient.mk (Ideal.span {algebraMap O O_E U.ϖ}) a :=
            Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨z, by simpa using hz⟩)
          simpa [ha] using hmk
      change Nat.card S₁ = (U.resCard + 1) * U.resCard ^ (1 - 1)
      rw [Nat.sub_self, pow_zero, mul_one]
      exact (Nat.card_congr (Equiv.ofBijective toS₂ hbij)).trans (hf_card uq)
    | succ m =>
      -- Inductive step k + 1 → k + 2 with k = m + 1 ≥ 1 via Hensel lifting
      set n := m + 1
      have hn : 1 ≤ n := Nat.succ_pos m
      let S_hi := { y : QuotOE U (n + 1) //
        ∀ a : O_E, QuotOE.mk U (n + 1) a = y → U.ϖ ^ (n + 1) ∣ (U.quadNormInt a - (u₀ : O)) }
      let S_lo := { y : QuotOE U n //
        ∀ a : O_E, QuotOE.mk U n a = y → U.ϖ ^ n ∣ (U.quadNormInt a - (u₀ : O)) }
      let _ : Finite S_hi := Subtype.finite
      let _ : Finite S_lo := Subtype.finite
      let _ : Fintype S_hi := Fintype.ofFinite S_hi
      let _ : Fintype S_lo := Fintype.ofFinite S_lo
      let proj : S_hi → S_lo := fun ⟨y, hy⟩ ↦
        ⟨QuotOE.proj U n y, fun a ha ↦ by
          obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective y
          change QuotOE.mk U (n + 1) a₀ = y at ha₀
          rw [← ha₀, QuotOE.proj_mk] at ha
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha) with ⟨z, hz⟩
          have haeq : a = a₀ + algebraMap O O_E (U.ϖ ^ n) * z := by linear_combination hz
          have hdiff : U.quadNormInt a - U.quadNormInt a₀ =
              U.ϖ ^ n * (U.quadTraceInt (star a₀ * z) + U.ϖ ^ n * U.quadNormInt z) := by
            apply U.algebraMap_O_OE_inj
            simp only [map_sub, map_mul, map_add, U.algebraMap_O_OE_quadNormInt,
              U.algebraMap_O_OE_quadTraceInt, haeq, star_add, star_mul, star_star,
              U.star_algebraMap_O_OE]
            ring
          rcases dvd_trans (pow_dvd_pow U.ϖ (Nat.le_succ n)) (hy a₀ ha₀) with ⟨c, hc⟩
          exact ⟨U.quadTraceInt (star a₀ * z) + U.ϖ ^ n * U.quadNormInt z + c,
            by linear_combination hdiff + hc⟩⟩
      have hfiber : ∀ y₀ : S_lo, Nat.card { y : S_hi // proj y = y₀ } = U.resCard := by
        intro ⟨y₀, hy₀⟩
        obtain ⟨a, ha_eq⟩ := Ideal.Quotient.mk_surjective y₀
        change QuotOE.mk U n a = y₀ at ha_eq
        subst ha_eq
        rcases hy₀ a rfl with ⟨c, hc⟩
        have hu_a : IsUnit a := by
          have hu_norm : IsUnit (U.quadNormInt a) := by
            by_contra hnu
            have hmem : U.quadNormInt a ∈ Ideal.span {U.ϖ} :=
              U.hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).2 hnu
            rcases Ideal.mem_span_singleton.mp hmem with ⟨r, hr⟩
            have hdvd1 : U.ϖ ∣ (U.quadNormInt a - (u₀ : O)) :=
              dvd_trans (dvd_pow_self U.ϖ (by omega : n ≠ 0)) ⟨c, hc⟩
            rcases hdvd1 with ⟨s, hs⟩
            have hu0_dvd : U.ϖ ∣ (u₀ : O) := ⟨r - s, by linear_combination hr - hs⟩
            exact U.hϖ.not_isUnit (isUnit_of_dvd_unit hu0_dvd u₀.isUnit)
          exact isUnit_of_mul_isUnit_left
            (U.algebraMap_O_OE_quadNormInt a ▸ hu_norm.map (algebraMap O O_E))
        rcases hu_a with ⟨au, hau⟩
        -- Linear trace map L : QuotOE U 1 →+ QuotO U 1 given by z ↦ Tr(star a * z) mod ϖ
        let L : QuotOE U 1 →+ QuotO U 1 :=
          QuotientAddGroup.lift (Ideal.span {algebraMap O O_E (U.ϖ ^ 1)}).toAddSubgroup
            { toFun := fun z ↦ QuotO.mk U 1 (U.quadTraceInt (star a * z))
              map_zero' := by simp
              map_add' := fun z₁ z₂ ↦ by rw [mul_add, map_add, map_add] }
            (fun z hz ↦ by
              rcases Ideal.mem_span_singleton.mp hz with ⟨w, rfl⟩
              change QuotO.mk U 1 (U.quadTraceInt (star a * (algebraMap O O_E (U.ϖ ^ 1) * w))) = 0
              rw [show star a * (algebraMap O O_E (U.ϖ ^ 1) * w) = U.ϖ ^ 1 • (star a * w) by
                rw [Algebra.smul_def]; ring, map_smul, smul_eq_mul]
              exact Ideal.Quotient.eq_zero_iff_mem.mpr
                (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
        have hL_surj : Function.Surjective L := fun r ↦ by
          obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨t, ht⟩ := U.exists_quadTraceInt_eq_one
          let z : O_E := algebraMap O O_E r₀ * (star ((au⁻¹ : O_Eˣ) : O_E) * t)
          refine ⟨QuotOE.mk U 1 z, ?_⟩
          change QuotO.mk U 1 (U.quadTraceInt (star a * z)) = QuotO.mk U 1 r₀
          have hmul : star a * z = r₀ • t := by
            rw [Algebra.smul_def, ← hau]
            calc star (au : O_E) * (algebraMap O O_E r₀ * (star ((au⁻¹ : O_Eˣ) : O_E) * t))
                  = algebraMap O O_E r₀ * (star (((au⁻¹ : O_Eˣ) : O_E) * (au : O_E)) * t) := by
                      rw [star_mul]; ring
              _ = algebraMap O O_E r₀ * t := by rw [Units.inv_mul, star_one, one_mul]
          rw [hmul, map_smul, ht, smul_eq_mul, mul_one]
        have hcard_Lfib : Nat.card { z : QuotOE U 1 // L z = QuotO.mk U 1 (-c) } = U.resCard := by
          obtain ⟨z₀, hz₀⟩ := hL_surj (QuotO.mk U 1 (-c))
          have hbijK : { z : QuotOE U 1 // L z = QuotO.mk U 1 (-c) } ≃ L.ker :=
            { toFun := fun ⟨z, hz⟩ ↦ ⟨z - z₀, by simp [map_sub, hz, hz₀]⟩
              invFun := fun ⟨w, hw⟩ ↦ ⟨w + z₀, by simp [map_add, L.mem_ker.mp hw, hz₀]⟩
              left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sub_add_cancel z z₀)
              right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (add_sub_cancel_right w z₀) }
          have hcardQ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L.ker
          let eQ := QuotientAddGroup.quotientKerEquivOfSurjective L hL_surj
          rw [Nat.card_congr eQ.toEquiv, QuotOE.card, QuotO.card, pow_one, mul_one,
            sq] at hcardQ
          rw [Nat.card_congr hbijK]
          exact Nat.eq_of_mul_eq_mul_left U.resCard_pos (by linarith)
        -- Bijection between `{ y : S_hi // proj y = ⟨QuotOE.mk U n a, hy₀⟩ }`
        -- and `{ z // L z = -c }`
        let lift1 : QuotOE U 1 → O_E := fun z ↦ (Ideal.Quotient.mk_surjective z).choose
        have hlift1 : ∀ z : QuotOE U 1, QuotOE.mk U 1 (lift1 z) = z :=
          fun z ↦ (Ideal.Quotient.mk_surjective z).choose_spec
        let φ : { z : QuotOE U 1 // L z = QuotO.mk U 1 (-c) } →
            { y : S_hi // proj y = ⟨QuotOE.mk U n a, hy₀⟩ } := fun ⟨z, hz⟩ ↦
          let z₀ := lift1 z
          have hdiv_z0 : U.ϖ ^ (n + 1) ∣
              (U.quadNormInt (a + algebraMap O O_E (U.ϖ ^ n) * z₀) - (u₀ : O)) := by
            have hL0 : QuotO.mk U 1 (U.quadTraceInt (star a * z₀)) = QuotO.mk U 1 (-c) :=
              (congrArg L (hlift1 z)).trans hz
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hL0) with ⟨r, hr⟩
            have htr : U.quadTraceInt (star a * z₀) + c = U.ϖ * r := by
              rw [pow_one] at hr; linear_combination hr
            have hnorm_exp : U.quadNormInt (a + algebraMap O O_E (U.ϖ ^ n) * z₀) - (u₀ : O) =
                U.ϖ ^ n * (U.quadTraceInt (star a * z₀) + c) +
                  U.ϖ ^ (2 * n) * U.quadNormInt z₀ := by
              have h1 : U.quadNormInt (a + algebraMap O O_E (U.ϖ ^ n) * z₀) - U.quadNormInt a =
                  U.ϖ ^ n * U.quadTraceInt (star a * z₀) +
                    U.ϖ ^ (2 * n) * U.quadNormInt z₀ := by
                apply U.algebraMap_O_OE_inj
                simp only [map_sub, map_add, map_mul, U.algebraMap_O_OE_quadNormInt,
                  U.algebraMap_O_OE_quadTraceInt, star_add, star_mul, star_star,
                  U.star_algebraMap_O_OE, two_mul, pow_add]
                ring
              linear_combination h1 + hc
            rw [hnorm_exp, htr]
            refine dvd_add ⟨r, by rw [pow_succ]; ring⟩ ?_
            exact dvd_mul_of_dvd_left (pow_dvd_pow U.ϖ (by omega : n + 1 ≤ 2 * n)) _
          ⟨⟨QuotOE.mk U (n + 1) (a + algebraMap O O_E (U.ϖ ^ n) * z₀), fun a' ha' ↦ by
            change Ideal.Quotient.mk _ a' = Ideal.Quotient.mk _ _ at ha'
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha') with ⟨w, hw⟩
            have ha'eq : a' = (a + algebraMap O O_E (U.ϖ ^ n) * z₀) +
                algebraMap O O_E (U.ϖ ^ (n + 1)) * w := by linear_combination hw
            have hdiff : U.quadNormInt a' -
                U.quadNormInt (a + algebraMap O O_E (U.ϖ ^ n) * z₀) =
                U.ϖ ^ (n + 1) * (U.quadTraceInt
                  (star (a + algebraMap O O_E (U.ϖ ^ n) * z₀) * w) +
                    U.ϖ ^ (n + 1) * U.quadNormInt w) := by
              apply U.algebraMap_O_OE_inj
              simp only [map_sub, map_mul, map_add, U.algebraMap_O_OE_quadNormInt,
                U.algebraMap_O_OE_quadTraceInt, ha'eq, star_add, star_mul, star_star,
                U.star_algebraMap_O_OE]
              ring
            rcases hdiv_z0 with ⟨d, hd⟩
            exact ⟨U.quadTraceInt (star (a + algebraMap O O_E (U.ϖ ^ n) * z₀) * w) +
                U.ϖ ^ (n + 1) * U.quadNormInt w + d, by linear_combination hdiff + hd⟩⟩,
            Subtype.ext (by
              change QuotOE.proj U n
                (QuotOE.mk U (n + 1) (a + algebraMap O O_E (U.ϖ ^ n) * z₀)) =
                QuotOE.mk U n a
              rw [QuotOE.proj_mk]
              exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨z₀, by ring⟩))⟩
        have hφ_bij : Function.Bijective φ := by
          refine ⟨fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq ↦ Subtype.ext ?_, fun ⟨⟨y, hy⟩, hpy⟩ ↦ ?_⟩
          · dsimp only
            have h1 : QuotOE.mk U (n + 1) (a + algebraMap O O_E (U.ϖ ^ n) * lift1 z₁) =
                QuotOE.mk U (n + 1) (a + algebraMap O O_E (U.ϖ ^ n) * lift1 z₂) :=
              congrArg (fun x ↦ x.1.1) heq
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨w, hw⟩
            rw [← hlift1 z₁, ← hlift1 z₂]
            apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
            refine ⟨w, mul_pow_varpi_cancel_OE U n ?_⟩
            calc algebraMap O O_E (U.ϖ ^ n) * (lift1 z₁ - lift1 z₂)
                  = (a + algebraMap O O_E (U.ϖ ^ n) * lift1 z₁) -
                      (a + algebraMap O O_E (U.ϖ ^ n) * lift1 z₂) := by ring
              _ = algebraMap O O_E (U.ϖ ^ (n + 1)) * w := hw
              _ = algebraMap O O_E (U.ϖ ^ n) * (algebraMap O O_E (U.ϖ ^ 1) * w) := by
                    rw [← mul_assoc, ← map_mul, ← pow_add]
          · obtain ⟨a', ha'eq0⟩ := Ideal.Quotient.mk_surjective y
            change QuotOE.mk U (n + 1) a' = y at ha'eq0
            subst ha'eq0
            have hpa : QuotOE.mk U n a' = QuotOE.mk U n a := by
              have := congrArg Subtype.val hpy
              simpa [proj, QuotOE.proj_mk] using this
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hpa) with ⟨z₀, hz₀⟩
            have ha'eq : a' = a + algebraMap O O_E (U.ϖ ^ n) * z₀ := by linear_combination hz₀
            have hdiv := hy a' rfl
            rw [ha'eq] at hdiv
            have hnorm_exp : U.quadNormInt (a + algebraMap O O_E (U.ϖ ^ n) * z₀) - (u₀ : O) =
                U.ϖ ^ n * (U.quadTraceInt (star a * z₀) + c +
                  U.ϖ ^ n * U.quadNormInt z₀) := by
              have h1 : U.quadNormInt (a + algebraMap O O_E (U.ϖ ^ n) * z₀) - U.quadNormInt a =
                  U.ϖ ^ n * (U.quadTraceInt (star a * z₀) + U.ϖ ^ n * U.quadNormInt z₀) := by
                apply U.algebraMap_O_OE_inj
                simp only [map_sub, map_add, map_mul, U.algebraMap_O_OE_quadNormInt,
                  U.algebraMap_O_OE_quadTraceInt, star_add, star_mul, star_star,
                  U.star_algebraMap_O_OE]
                ring
              linear_combination h1 + hc
            rcases hdiv with ⟨d, hd⟩
            have hdvd1 : U.ϖ ∣ (U.quadTraceInt (star a * z₀) + c +
                U.ϖ ^ n * U.quadNormInt z₀) := by
              refine ⟨d, mul_left_cancel₀ (pow_ne_zero n U.hϖ.ne_zero) ?_⟩
              calc U.ϖ ^ n * (U.quadTraceInt (star a * z₀) + c + U.ϖ ^ n * U.quadNormInt z₀)
                    = U.quadNormInt (a + algebraMap O O_E (U.ϖ ^ n) * z₀) - (u₀ : O) :=
                        hnorm_exp.symm
                _ = U.ϖ ^ (n + 1) * d := hd
                _ = U.ϖ ^ n * (U.ϖ * d) := by rw [pow_succ, mul_assoc]
            have hLz : L (QuotOE.mk U 1 z₀) = QuotO.mk U 1 (-c) := by
              change QuotO.mk U 1 (U.quadTraceInt (star a * z₀)) = QuotO.mk U 1 (-c)
              apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton, pow_one, sub_neg_eq_add]
              rcases hdvd1 with ⟨r, hr⟩
              rcases dvd_pow_self U.ϖ (by omega : n ≠ 0) with ⟨s, hs⟩
              exact ⟨r - s * U.quadNormInt z₀, by linear_combination hr - hs * U.quadNormInt z₀⟩
            refine ⟨⟨QuotOE.mk U 1 z₀, hLz⟩, Subtype.ext (Subtype.ext ?_)⟩
            change QuotOE.mk U (n + 1) (a + algebraMap O O_E (U.ϖ ^ n) * lift1 (QuotOE.mk U 1 z₀)) =
              QuotOE.mk U (n + 1) a'
            rw [ha'eq]
            have hlift_eq := hlift1 (QuotOE.mk U 1 z₀)
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hlift_eq) with ⟨w, hw⟩
            apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton]
            refine ⟨w, ?_⟩
            calc (a + algebraMap O O_E (U.ϖ ^ n) * lift1 (QuotOE.mk U 1 z₀)) -
                  (a + algebraMap O O_E (U.ϖ ^ n) * z₀)
                  = algebraMap O O_E (U.ϖ ^ n) * (lift1 (QuotOE.mk U 1 z₀) - z₀) := by ring
              _ = algebraMap O O_E (U.ϖ ^ n) * (algebraMap O O_E (U.ϖ ^ 1) * w) := by rw [hw]
              _ = algebraMap O O_E (U.ϖ ^ (n + 1)) * w := by
                    rw [← mul_assoc, ← map_mul, ← pow_add]
        rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), hcard_Lfib]
      have hsum : Nat.card S_hi = ∑ y₀ : S_lo, Nat.card { y : S_hi // proj y = y₀ } := by
        classical
        simp only [Nat.card_eq_fintype_card]
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr
          { toFun := fun y ↦ ⟨proj y, ⟨y, rfl⟩⟩
            invFun := fun ⟨_, ⟨y, _⟩⟩ ↦ y
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl }
      change Nat.card S_hi = _
      rw [hsum]
      simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card]
      rw [show Nat.card S_lo = (U.resCard + 1) * U.resCard ^ (n - 1) from ih hn u₀,
        show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
      ring

/-- In the inert case (`U.quadSign = -1`), for `1 ≤ k ≤ m` and unit `u₀ ∈ Oˣ`, the number of
solutions `y ∈ O_E / (ϖ^m)` to `Nm(a) ≡ u₀ (mod ϖ^k)` equals `(q + 1) * q ^ (2 * m - k - 1)`. -/
theorem card_inert_norm_mod_pow (U : UnramifiedQuadEtale O F O_E E)
    (hinert : U.quadSign = -1) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (u₀ : Oˣ) :
    Nat.card { y : QuotOE U m //
      ∀ a : O_E, QuotOE.mk U m a = y → U.ϖ ^ k ∣ (U.quadNormInt a - (u₀ : O)) } =
      (U.resCard + 1) * U.resCard ^ (2 * m - k - 1) := by
  let S_hi := { y : QuotOE U m //
    ∀ a : O_E, QuotOE.mk U m a = y → U.ϖ ^ k ∣ (U.quadNormInt a - (u₀ : O)) }
  let S_lo := { y : QuotOE U k //
    ∀ a : O_E, QuotOE.mk U k a = y → U.ϖ ^ k ∣ (U.quadNormInt a - (u₀ : O)) }
  let _ : Finite S_hi := Subtype.finite
  let _ : Finite S_lo := Subtype.finite
  let _ : Fintype S_hi := Fintype.ofFinite S_hi
  let _ : Fintype S_lo := Fintype.ofFinite S_lo
  have hle : Ideal.span {algebraMap O O_E (U.ϖ ^ m)} ≤
      Ideal.span {algebraMap O O_E (U.ϖ ^ k)} :=
    Ideal.span_singleton_le_span_singleton.mpr (by
      rw [map_pow, map_pow]; exact pow_dvd_pow _ hkm)
  let π : QuotOE U m →+* QuotOE U k := Ideal.Quotient.factor hle
  have hπ_mk : ∀ a : O_E, π (QuotOE.mk U m a) = QuotOE.mk U k a :=
    fun a ↦ Ideal.Quotient.factor_mk hle a
  have hnorm_mod : ∀ a₁ a₂ : O_E, QuotOE.mk U k a₁ = QuotOE.mk U k a₂ →
      U.ϖ ^ k ∣ (U.quadNormInt a₁ - U.quadNormInt a₂) := fun a₁ a₂ h ↦ by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h) with ⟨z, hz⟩
    have ha : a₁ = a₂ + algebraMap O O_E (U.ϖ ^ k) * z := by linear_combination hz
    refine ⟨U.quadTraceInt (star a₂ * z) + U.ϖ ^ k * U.quadNormInt z, ?_⟩
    apply U.algebraMap_O_OE_inj
    simp only [map_sub, map_mul, map_add, U.algebraMap_O_OE_quadNormInt,
      U.algebraMap_O_OE_quadTraceInt, ha, star_add, star_mul, star_star, U.star_algebraMap_O_OE]
    ring
  let proj : S_hi → S_lo := fun ⟨y, hy⟩ ↦
    ⟨π y, fun a ha ↦ by
      obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective y
      change QuotOE.mk U m a₀ = y at ha₀
      have hmk : QuotOE.mk U k a = QuotOE.mk U k a₀ := by
        rw [ha, ← ha₀, hπ_mk]
      rcases hnorm_mod a a₀ hmk with ⟨r, hr⟩
      rcases hy a₀ ha₀ with ⟨s, hs⟩
      exact ⟨r + s, by linear_combination hr + hs⟩⟩
  have hfiber : ∀ y₀ : S_lo, Nat.card { y : S_hi // proj y = y₀ } = U.resCard ^ (2 * (m - k)) := by
    intro ⟨y₀, hy₀⟩
    obtain ⟨a, ha_eq⟩ := Ideal.Quotient.mk_surjective y₀
    change QuotOE.mk U k a = y₀ at ha_eq
    subst ha_eq
    let K := { x : QuotOE U m // ∃ z : O_E, QuotOE.mk U m (algebraMap O O_E (U.ϖ ^ k) * z) = x }
    let e : K ≃ { y : S_hi // proj y = ⟨QuotOE.mk U k a, hy₀⟩ } :=
      { toFun := fun x ↦
          ⟨⟨QuotOE.mk U m a + x.1, fun a' ha' ↦ by
            obtain ⟨z, hz⟩ := x.2
            have hmk : QuotOE.mk U k a' = QuotOE.mk U k a := by
              have h1 := congrArg π ha'
              rw [map_add, ← hz, hπ_mk, hπ_mk, hπ_mk] at h1
              have hz0 : QuotOE.mk U k (algebraMap O O_E (U.ϖ ^ k) * z) = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr
                  (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
              rw [hz0, add_zero] at h1
              exact h1
            rcases hnorm_mod a' a hmk with ⟨r, hr⟩
            rcases hy₀ a rfl with ⟨s, hs⟩
            exact ⟨r + s, by linear_combination hr + hs⟩⟩,
            Subtype.ext (by
              obtain ⟨z, hz⟩ := x.2
              change π (QuotOE.mk U m a + x.1) = QuotOE.mk U k a
              rw [map_add, ← hz, hπ_mk, hπ_mk]
              have hz0 : QuotOE.mk U k (algebraMap O O_E (U.ϖ ^ k) * z) = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr
                  (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
              rw [hz0, add_zero])⟩
        invFun := fun ⟨⟨y, _⟩, hpy⟩ ↦
          ⟨y - QuotOE.mk U m a, by
            obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective y
            change QuotOE.mk U m a' = y at ha'
            subst ha'
            have h1 : QuotOE.mk U k a' = QuotOE.mk U k a := by
              have := congrArg Subtype.val hpy
              simpa [proj, hπ_mk] using this
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨z, hz⟩
            exact ⟨z, by rw [← hz, map_sub]⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (add_sub_cancel_left _ x)
        right_inv := fun ⟨⟨y, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (add_sub_cancel _ _)) }
    rw [← Nat.card_congr e, card_quotOE_dvd U hkm]
  have hsum : Nat.card S_hi = ∑ y₀ : S_lo, Nat.card { y : S_hi // proj y = y₀ } := by
    classical
    simp only [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun y ↦ ⟨proj y, ⟨y, rfl⟩⟩
        invFun := fun ⟨_, ⟨y, _⟩⟩ ↦ y
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl }
  change Nat.card S_hi = _
  rw [hsum]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  rw [show Nat.card S_lo = (U.resCard + 1) * U.resCard ^ (k - 1) from
    card_inert_norm_mod_pow_eq U hinert k hk u₀, mul_assoc, ← pow_add]
  congr 2; omega

/-- Multiplicativity of the integral Hermitian determinant under congruence `Gᴴ * B' * G = B`. -/
theorem hermDetInt_mul_factor (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {B G B' : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hB' : B'.IsHermitian)
    (hG : Gᴴ * B' * G = B) :
    hermDetInt U B = U.quadNormInt G.det * hermDetInt U B' := by
  apply U.algebraMap_O_OE_inj
  rw [map_mul, U.algebraMap_O_OE_quadNormInt, algebraMap_hermDetInt U hB,
    algebraMap_hermDetInt U hB', ← hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

end InertNormCount

end UnitarySiegel
