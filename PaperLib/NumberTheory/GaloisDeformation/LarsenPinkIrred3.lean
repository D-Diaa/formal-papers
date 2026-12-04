module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Polarized Galois Matrices, Adequacy, and Larsen's Density-One Calculus

This module develops the linear-algebraic, group-theoretic, and prime-density foundations for
three-dimensional polarized compatible Galois representations, residual irreducibility, adequacy in
dimension `3`, and prime-switching arguments:
1. **Polarized `3 × 3` matrices**: pairing `antiDiagPol3`, similitude `IsPolarizedMat3`, guarded
   contragredient `polarizedDual3`, `extSqTrace3`, `revCharPoly3`, and regular weights.
2. **Irreducibility and Burnside spanning on `M₃(K)`**: `diagMat3`, `permCycle3`, `crossProd3`,
   `isIrredPair3_of_no_common_eigvec`, and `span_diag_cycle_eq_top`.
3. **Adequacy in dimension `3` over `𝔽_p`**: `adequacyPrimeThreshold`, `tracelessSubmod3`,
   `IsAdequateSet3`, `traceless_coinvariants_vanish`, and `isAdequateSet3_monomialToricSet3`.
4. **Larsen's density-one calculus**: `CompatibleGalSpec3`, `LarsenMonodromySpec3`,
   `HasPrimeDensity1`, and `exists_good_adequate_prime_ge`.
5. **Ground instances and sharpness**: symmetric-square, weight-four, and trihedral specifications,
   plus parabolic, imprimitive, and characteristic-`3` counterexamples.

## Main declarations

* `IsPolarizedMat3`, `polarizedDual3`, `extSqTrace3`, `revCharPoly3` (polarized `3 × 3` matrices).
* `isIrredPair3_of_no_common_eigvec`, `span_diag_cycle_eq_top` (Burnside spanning on `M₃(K)`).
* `IsAdequateSet3`, `traceless_coinvariants_vanish`, `isAdequateSet3_monomialToricSet3` (adequacy).
* `CompatibleGalSpec3`, `LarsenMonodromySpec3`, `exists_good_adequate_prime_ge` (prime switching).
* `not_isAdequateSet3_of_parabolic`, `not_isAdequateSet3_imprimitive`,
  `not_isAdequateSet3_mod_three` (sharpness counterexamples).

## Source correspondence

* M. Larsen (1995), *Maximality of Galois actions for compatible systems*, Duke Math. J. 80,
  601–630.
* C. B. Khare, M. Larsen, and G. Savin (2008), *Functoriality and the inverse Galois problem*,
  Int. Math. Res. Not. 2008, Art. ID rnn009.
* J. Thorne (2012), *On the automorphy of `l`-adic Galois representations with small residual
  image*, J. Inst. Math. Jussieu 11, 855–920.
* T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor (2014), *Potential automorphy and change of
  weight*, Ann. of Math. (2) 179, 501–609.
-/
@[expose] public section
open Matrix Module Polynomial
namespace NumberTheory.GaloisDeformation.LarsenPinkIrred3
private theorem vec3_ext {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  funext fun | 0 => h0 | 1 => h1 | 2 => h2
/-! ### 1. Polarized `3 × 3` Galois Matrices and Multiplier Similitude -/
section PolarizedRing
/-- Concrete symmetric anti-diagonal polarization matrix `antiDiag(1, -1, 1)` in `M₃(R)`. -/
def antiDiagPol3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1 else if i = 1 ∧ j = 1 then -1 else if i = 2 ∧ j = 0 then 1 else 0
variable {R : Type*} [CommRing R]
/-- `antiDiagPol3 R` is symmetric (`J₃ᵀ = J₃`). -/
@[scoped simp] theorem transpose_antiDiagPol3 : (antiDiagPol3 R)ᵀ = antiDiagPol3 R :=
  Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by simp [antiDiagPol3]
/-- `antiDiagPol3 R` is involutive (`J₃ * J₃ = 1`). -/
@[scoped simp] theorem antiDiagPol3_mul_self : antiDiagPol3 R * antiDiagPol3 R = 1 :=
  Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by
      simp [Matrix.mul_apply, antiDiagPol3]
/-- The determinant of `antiDiagPol3 R` is `1`. -/
@[scoped simp] theorem det_antiDiagPol3 : (antiDiagPol3 R).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [antiDiagPol3]
/-- The trace of `antiDiagPol3 R` is `-1`. -/
@[scoped simp] theorem trace_antiDiagPol3 : (antiDiagPol3 R).trace = -1 := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp [antiDiagPol3]
/-- A matrix `g ∈ M₃(R)` is polarized with similitude multiplier `μ ∈ R` if `gᵀ J₃ g = μ J₃`. -/
def IsPolarizedMat3 (g : Matrix (Fin 3) (Fin 3) R) (μ : R) : Prop :=
  gᵀ * antiDiagPol3 R * g = μ • antiDiagPol3 R
/-- The `3 × 3` identity matrix is polarized with multiplier `1`. -/
theorem isPolarizedMat3_one : IsPolarizedMat3 (1 : Matrix (Fin 3) (Fin 3) R) 1 := by
  simp [IsPolarizedMat3]
/-- Polarized `3 × 3` matrices are closed under multiplication, multiplying similitude factors. -/
theorem IsPolarizedMat3.mul {g₁ g₂ : Matrix (Fin 3) (Fin 3) R} {μ₁ μ₂ : R}
    (h₁ : IsPolarizedMat3 g₁ μ₁) (h₂ : IsPolarizedMat3 g₂ μ₂) :
    IsPolarizedMat3 (g₁ * g₂) (μ₁ * μ₂) := by
  rw [IsPolarizedMat3, Matrix.transpose_mul]
  calc
    g₂ᵀ * g₁ᵀ * antiDiagPol3 R * (g₁ * g₂)
        = g₂ᵀ * (g₁ᵀ * antiDiagPol3 R * g₁) * g₂ := by simp [Matrix.mul_assoc]
    _ = g₂ᵀ * (μ₁ • antiDiagPol3 R) * g₂ := by rw [h₁]
    _ = μ₁ • (g₂ᵀ * antiDiagPol3 R * g₂) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (μ₁ * μ₂) • antiDiagPol3 R := by rw [h₂, smul_smul]
/-- Scalar `3 × 3` matrices `scalar (Fin 3) c` are polarized with multiplier `c ^ 2`. -/
theorem isPolarizedMat3_scalar (c : R) : IsPolarizedMat3 (Matrix.scalar (Fin 3) c) (c ^ 2) := by
  rw [IsPolarizedMat3]
  ext i j
  simp [Matrix.scalar_apply, sq, mul_assoc, mul_comm]
/-- For any polarized `3 × 3` matrix with multiplier `μ`, `(det g) ^ 2 = μ ^ 3`. -/
theorem IsPolarizedMat3.det_sq_eq_cube {g : Matrix (Fin 3) (Fin 3) R} {μ : R}
    (hg : IsPolarizedMat3 g μ) : g.det ^ 2 = μ ^ 3 := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_antiDiagPol3] at hdet
  rw [Matrix.det_smul, Fintype.card_fin, det_antiDiagPol3, mul_one, mul_one, ← sq] at hdet
  exact hdet
/-- Explicit contragredient dual `μInv • (J₃ * gᵀ * J₃)` attached to an inverse multiplier. -/
def polarizedDual3 (g : Matrix (Fin 3) (Fin 3) R) (μInv : R) : Matrix (Fin 3) (Fin 3) R :=
  μInv • (antiDiagPol3 R * gᵀ * antiDiagPol3 R)
/-- Left inverse identity `polarizedDual3 g μInv * g = 1` under `μInv * μ = 1`. -/
theorem polarizedDual3_mul_self {g : Matrix (Fin 3) (Fin 3) R} {μ μInv : R}
    (hg : IsPolarizedMat3 g μ) (hμ : μInv * μ = 1) : polarizedDual3 g μInv * g = 1 := by
  unfold polarizedDual3
  have hassoc : (antiDiagPol3 R * gᵀ * antiDiagPol3 R) * g =
      antiDiagPol3 R * (gᵀ * antiDiagPol3 R * g) := by simp [Matrix.mul_assoc]
  rw [Matrix.smul_mul, hassoc, hg, Matrix.mul_smul, smul_smul, hμ, antiDiagPol3_mul_self, one_smul]
/-- Right inverse identity `g * polarizedDual3 g μInv = 1` and unit determinant under
`μInv * μ = 1`. -/
theorem mul_polarizedDual3_self {g : Matrix (Fin 3) (Fin 3) R} {μ μInv : R}
    (hg : IsPolarizedMat3 g μ) (hμ : μInv * μ = 1) :
    g * polarizedDual3 g μInv = 1 ∧ IsUnit g.det := by
  have hleft := polarizedDual3_mul_self hg hμ
  have hdet : (polarizedDual3 g μInv).det * g.det = 1 := by
    rw [← Matrix.det_mul, hleft, Matrix.det_one]
  have hdet' : g.det * (polarizedDual3 g μInv).det = 1 :=
    (mul_comm (polarizedDual3 g μInv).det g.det).symm.trans hdet
  exact ⟨mul_eq_one_comm.mp hleft, ⟨⟨g.det, (polarizedDual3 g μInv).det, hdet', hdet⟩, rfl⟩⟩
/-- The contragredient inverse `polarizedDual3 g μInv` is polarized with multiplier `μInv`. -/
theorem isPolarizedMat3_polarizedDual3 {g : Matrix (Fin 3) (Fin 3) R} {μ μInv : R}
    (hg : IsPolarizedMat3 g μ) (hμ : μInv * μ = 1) :
    IsPolarizedMat3 (polarizedDual3 g μInv) μInv := by
  have hright := (mul_polarizedDual3_self hg hμ).1
  set h := polarizedDual3 g μInv
  have hrel : hᵀ * (gᵀ * antiDiagPol3 R * g) * h = antiDiagPol3 R := by
    calc hᵀ * (gᵀ * antiDiagPol3 R * g) * h
        = (g * h)ᵀ * antiDiagPol3 R * (g * h) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = antiDiagPol3 R := by
          rw [hright]
          simp
  rw [hg] at hrel
  rw [IsPolarizedMat3]
  calc hᵀ * antiDiagPol3 R * h = (μInv * μ) • (hᵀ * antiDiagPol3 R * h) := by rw [hμ, one_smul]
    _ = μInv • (hᵀ * (μ • antiDiagPol3 R) * h) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = μInv • antiDiagPol3 R := by rw [hrel]
/-- Trace of the contragredient dual: `trace (polarizedDual3 g μInv) = μInv * trace g`. -/
@[scoped simp] theorem trace_polarizedDual3 (g : Matrix (Fin 3) (Fin 3) R) (μInv : R) :
    (polarizedDual3 g μInv).trace = μInv * g.trace := by
  unfold polarizedDual3
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.trace_mul_comm (antiDiagPol3 R * gᵀ) (antiDiagPol3 R)]
  rw [← Matrix.mul_assoc, antiDiagPol3_mul_self, Matrix.one_mul, Matrix.trace_transpose]
/-- Exterior-square trace `tr(Λ² g)` given by the sum of the three `2 × 2` principal minors. -/
def extSqTrace3 (g : Matrix (Fin 3) (Fin 3) R) : R :=
  (g 0 0 * g 1 1 - g 0 1 * g 1 0) + (g 0 0 * g 2 2 - g 0 2 * g 2 0) +
    (g 1 1 * g 2 2 - g 1 2 * g 2 1)
/-- `extSqTrace3 g` equals the matrix trace of the classical adjugate `adjugate g`. -/
theorem trace_adjugate_eq_extSqTrace3 (g : Matrix (Fin 3) (Fin 3) R) :
    (Matrix.adjugate g).trace = extSqTrace3 g := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.adjugate_apply, Matrix.det_fin_three,
    Matrix.updateRow_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]
  unfold extSqTrace3
  ring
/-- Exterior-square trace duality `extSqTrace3 g = det g * trace (polarizedDual3 g μInv)`. -/
theorem extSqTrace3_eq_det_mul_trace_dual {g : Matrix (Fin 3) (Fin 3) R} {μ μInv : R}
    (hg : IsPolarizedMat3 g μ) (hμ : μInv * μ = 1) :
    extSqTrace3 g = g.det * (polarizedDual3 g μInv).trace ∧
      (g.det = μ →
        extSqTrace3 g = μ * (polarizedDual3 g μInv).trace ∧ extSqTrace3 g = g.trace) := by
  have hleft := polarizedDual3_mul_self hg hμ
  have hadj : Matrix.adjugate g = g.det • polarizedDual3 g μInv := by
    calc Matrix.adjugate g = polarizedDual3 g μInv * (g * Matrix.adjugate g) := by
          rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
      _ = g.det • polarizedDual3 g μInv := by
          rw [Matrix.mul_adjugate]
          simp
  have hmain : extSqTrace3 g = g.det * (polarizedDual3 g μInv).trace := by
    rw [← trace_adjugate_eq_extSqTrace3, hadj, Matrix.trace_smul, smul_eq_mul]
  refine ⟨hmain, fun hdet ↦ ⟨hdet ▸ hmain, ?_⟩⟩
  rw [hmain, hdet, trace_polarizedDual3, ← mul_assoc, mul_comm μ μInv, hμ, one_mul]
/-- Reverse characteristic polynomial `P_g(X) = det(I₃ - X g) ∈ R[X]` of `g ∈ M₃(R)`. -/
noncomputable def revCharPoly3 (g : Matrix (Fin 3) (Fin 3) R) : R[X] :=
  ((1 : Matrix (Fin 3) (Fin 3) R[X]) - (X : R[X]) • g.map (fun r ↦ C r)).det
/-- Explicit cubic expansion `det(I₃ - X g) = 1 - tr(g) X + tr(Λ² g) X² - det(g) X³`. -/
theorem revCharPoly3_eq_cubic (g : Matrix (Fin 3) (Fin 3) R) :
    revCharPoly3 g = 1 - C g.trace * X + C (extSqTrace3 g) * X ^ 2 - C g.det * X ^ 3 := by
  unfold revCharPoly3 extSqTrace3
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1), map_add, map_sub, map_mul]
  ring
/-- Whenever `det g ≠ 0`, `revCharPoly3 g` has polynomial degree `3`. -/
theorem degree_revCharPoly3 {g : Matrix (Fin 3) (Fin 3) R} (hg : g.det ≠ 0) :
    (revCharPoly3 g).degree = 3 := by
  rw [revCharPoly3_eq_cubic]
  have hlow : (1 - C g.trace * X + C (extSqTrace3 g) * X ^ 2).degree <
      (C (-g.det) * X ^ 3).degree := by
    rw [Polynomial.degree_C_mul_X_pow 3 (neg_ne_zero.mpr hg)]
    have h1 : (1 - C g.trace * X).degree ≤ 1 := by
      rw [show (1 : R[X]) - C g.trace * X = 1 + C (-g.trace) * X by simp [sub_eq_add_neg]]
      exact (Polynomial.degree_add_le _ _).trans
        (max_le (Polynomial.degree_one_le.trans (by decide)) (Polynomial.degree_C_mul_X_le _))
    exact lt_of_le_of_lt ((Polynomial.degree_add_le _ _).trans
      (max_le (h1.trans (by decide)) (Polynomial.degree_C_mul_X_pow_le 2 _))) (by decide)
  rw [show 1 - C g.trace * X + C (extSqTrace3 g) * X ^ 2 - C g.det * X ^ 3 =
      (1 - C g.trace * X + C (extSqTrace3 g) * X ^ 2) + C (-g.det) * X ^ 3 by simp [sub_eq_add_neg],
    Polynomial.degree_add_eq_right_of_degree_lt hlow]
  exact Polynomial.degree_C_mul_X_pow 3 (neg_ne_zero.mpr hg)
/-- Regular self-dual Hodge–Tate weight triple `(h₁, h₂, h₃) ∈ ℤ³`: `h₁ < h₂ < h₃` and
`h₁ + h₃ = 2 * h₂`. -/
def IsRegularWeight3 (h₁ h₂ h₃ : ℤ) : Prop := h₁ < h₂ ∧ h₂ < h₃ ∧ h₁ + h₃ = 2 * h₂
/-- Symmetric triples `(h - d, h, h + d)` with `0 < d` form regular polarized weight triples. -/
theorem isRegularWeight3_sub_add (h : ℤ) {d : ℤ} (hd : 0 < d) :
    IsRegularWeight3 (h - d) h (h + d) := ⟨by omega, by omega, by omega⟩
/-- Fontaine–Laffaille crystalline prime condition `h₁ ≤ h₃` and `h₃ - h₁ + 2 ≤ p`. -/
def IsFontaineLaffaille3 (h₁ h₃ : ℤ) (p : ℕ) : Prop := h₁ ≤ h₃ ∧ h₃ - h₁ + 2 ≤ (p : ℤ)
/-- Any `p` with `2 * d + 2 ≤ p` lies in the Fontaine–Laffaille range for `(h - d, h + d)`. -/
theorem isFontaineLaffaille3_sub_add (h : ℤ) {d : ℤ} {p : ℕ} (hd : 0 ≤ d)
    (hp : 2 * d + 2 ≤ (p : ℤ)) : IsFontaineLaffaille3 (h - d) (h + d) p := ⟨by omega, by omega⟩
/-- Any prime `p` satisfying Fontaine–Laffaille for a regular weight triple satisfies `5 ≤ p`. -/
theorem prime_ge_five_of_regular_fl {h₁ h₂ h₃ : ℤ} {p : ℕ}
    (hreg : IsRegularWeight3 h₁ h₂ h₃) (hfl : IsFontaineLaffaille3 h₁ h₃ p) (hp : p.Prime) :
    5 ≤ p := by
  have hge4 : 4 ≤ p := by
    have hlt1 := hreg.1
    have hlt2 := hreg.2.1
    have hbound := hfl.2
    omega
  by_contra hlt5
  have hp4 : p = 4 := by omega
  exact absurd (hp4 ▸ hp) (by decide)
end PolarizedRing
/-! ### 2. Concrete Absolute Irreducibility and Burnside Spanning on `M₃(K)` -/
section DiagVec
/-- Coordinate vector `(a, b, c) : Fin 3 → α`. -/
def diagVec3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a | 1 => b | 2 => c
@[scoped simp] theorem diagVec3_zero {α : Type*} (a b c : α) : diagVec3 a b c 0 = a := rfl
@[scoped simp] theorem diagVec3_one {α : Type*} (a b c : α) : diagVec3 a b c 1 = b := rfl
@[scoped simp] theorem diagVec3_two {α : Type*} (a b c : α) : diagVec3 a b c 2 = c := rfl
end DiagVec
section IrredRing
/-- Transitive `3`-cycle permutation matrix `P` with `P_{i, i+1} = 1`. -/
def permCycle3 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0
variable {R : Type*} [CommRing R]
/-- Explicit `3 × 3` diagonal matrix `diag(a, b, c)`. -/
def diagMat3 (a b c : R) : Matrix (Fin 3) (Fin 3) R := Matrix.diagonal (diagVec3 a b c)
/-- `diagMat3 1 1 1` is the `3 × 3` identity matrix. -/
@[scoped simp] theorem diagMat3_one : diagMat3 (1 : R) 1 1 = 1 :=
  Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by simp [diagMat3]
/-- Multiplication of `diagMat3` matrices multiplies diagonal entries componentwise. -/
@[scoped simp] theorem diagMat3_mul (a₁ b₁ c₁ a₂ b₂ c₂ : R) :
    diagMat3 a₁ b₁ c₁ * diagMat3 a₂ b₂ c₂ = diagMat3 (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) := by
  unfold diagMat3
  rw [Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (vec3_ext rfl rfl rfl)
/-- Natural powers of `diagMat3 a b c` raise diagonal entries to the `k`-th power. -/
@[scoped simp] theorem diagMat3_pow (a b c : R) (k : ℕ) :
    diagMat3 a b c ^ k = diagMat3 (a ^ k) (b ^ k) (c ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, diagMat3_mul, ← pow_succ, ← pow_succ, ← pow_succ]
/-- Determinant and trace of `diagMat3 a b c`. -/
theorem det_and_trace_diagMat3 (a b c : R) :
    (diagMat3 a b c).det = a * b * c ∧ (diagMat3 a b c).trace = a + b + c := by
  constructor
  · rw [diagMat3, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [mul_assoc]
  · rw [diagMat3, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp [add_assoc]
/-- `diagMat3 a b c` is polarized with multiplier `μ` whenever `a * c = μ` and `b ^ 2 = μ`. -/
theorem isPolarizedMat3_diagMat3 {a b c μ : R} (hac : a * c = μ) (hb : b ^ 2 = μ) :
    IsPolarizedMat3 (diagMat3 a b c) μ := by
  rw [IsPolarizedMat3, diagMat3, Matrix.diagonal_transpose]
  exact Matrix.ext fun
    | 0, 2 => by simp [Matrix.diagonal_mul, Matrix.mul_diagonal, antiDiagPol3, hac]
    | 1, 1 => by
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, antiDiagPol3, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.isValue, one_ne_zero,
        (by decide : (1 : Fin 3) ≠ 2), diagVec3_one, ← hb]
      ring
    | 2, 0 => by
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, antiDiagPol3, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.isValue, (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (2 : Fin 3) ≠ 1), zero_ne_one, diagVec3_two, diagVec3_zero, ← hac]
      ring
    | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 2 => by
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, antiDiagPol3]
/-- The `3`-cycle matrix has order `3`, determinant `1`, and trace `0`. -/
theorem permCycle3_props :
    permCycle3 R ^ 3 = 1 ∧ (permCycle3 R).det = 1 ∧ (permCycle3 R).trace = 0 := by
  refine ⟨Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, permCycle3], ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [permCycle3]
  · rw [Matrix.trace, Fin.sum_univ_three]
    simp [permCycle3]
/-- Orthogonality of `permCycle3 R`: `(permCycle3 R)ᵀ * permCycle3 R = 1`. -/
@[scoped simp] theorem transpose_mul_permCycle3 : (permCycle3 R)ᵀ * permCycle3 R = 1 :=
  Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by
      simp [Matrix.mul_apply, Fin.sum_univ_three, permCycle3]
/-- Cyclic shift commutation `permCycle3 R * diagMat3 a b c = diagMat3 b c a * permCycle3 R`. -/
theorem permCycle3_mul_diagMat3 (a b c : R) :
    permCycle3 R * diagMat3 a b c = diagMat3 b c a * permCycle3 R :=
  Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by
      simp [diagMat3, Matrix.mul_diagonal, Matrix.diagonal_mul, permCycle3]
private theorem cubed_of_shift {Q : Matrix (Fin 3) (Fin 3) R} (hQ : Q * Q * Q = 1)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R}
    (h12 : Q * diagMat3 a₁ b₁ c₁ = diagMat3 a₂ b₂ c₂ * Q)
    (h23 : Q * diagMat3 a₂ b₂ c₂ = diagMat3 a₃ b₃ c₃ * Q) :
    (diagMat3 a₁ b₁ c₁ * Q) ^ 3 = diagMat3 (a₁ * a₂ * a₃) (b₁ * b₂ * b₃) (c₁ * c₂ * c₃) := by
  set D₁ := diagMat3 a₁ b₁ c₁
  set D₂ := diagMat3 a₂ b₂ c₂
  set D₃ := diagMat3 a₃ b₃ c₃
  calc (D₁ * Q) ^ 3 = D₁ * (Q * D₁) * (Q * D₁) * Q := by
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    _ = (D₁ * D₂) * ((Q * D₂) * (Q * Q)) := by
        rw [h12]
        simp only [Matrix.mul_assoc]
    _ = (D₁ * D₂ * D₃) * (Q * Q * Q) := by
        rw [h23]
        simp only [Matrix.mul_assoc]
    _ = diagMat3 (a₁ * a₂ * a₃) (b₁ * b₂ * b₃) (c₁ * c₂ * c₃) := by
        rw [hQ, Matrix.mul_one, diagMat3_mul, diagMat3_mul]
/-- Third power of any monomial shift `diagMat3 a b c * permCycle3 R ^ s` (`s = 1` or `2`)
is `(a * b * c) • 1`. -/
theorem diagMat3_mul_permCycle3_cubed (a b c : R) :
    (diagMat3 a b c * permCycle3 R) ^ 3 = (a * b * c) • 1 ∧
      (diagMat3 a b c * permCycle3 R ^ 2) ^ 3 = (a * b * c) • 1 := by
  have hsc : ∀ x y z : R, x = a * b * c → y = a * b * c → z = a * b * c →
      diagMat3 x y z = (a * b * c) • (1 : Matrix (Fin 3) (Fin 3) R) := by
    rintro _ _ _ rfl rfl rfl
    exact Matrix.ext fun
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by simp [diagMat3]
  have hP3 : permCycle3 R * permCycle3 R * permCycle3 R = 1 := by
    simpa [pow_succ, pow_zero, Matrix.mul_assoc] using permCycle3_props (R := R) |>.1
  have hP2 : ∀ x y z : R,
      permCycle3 R ^ 2 * diagMat3 x y z = diagMat3 z x y * permCycle3 R ^ 2 := fun x y z ↦ by
    rw [sq, Matrix.mul_assoc, permCycle3_mul_diagMat3, ← Matrix.mul_assoc,
      permCycle3_mul_diagMat3, Matrix.mul_assoc]
  have hP6 : permCycle3 R ^ 2 * permCycle3 R ^ 2 * permCycle3 R ^ 2 = 1 := by
    calc permCycle3 R ^ 2 * permCycle3 R ^ 2 * permCycle3 R ^ 2
        = (permCycle3 R * permCycle3 R * permCycle3 R) ^ 2 := by simp only [sq, Matrix.mul_assoc]
      _ = 1 := by rw [hP3, one_pow]
  exact ⟨(cubed_of_shift hP3 (permCycle3_mul_diagMat3 a b c)
      (permCycle3_mul_diagMat3 b c a)).trans (hsc _ _ _ rfl (by ring) (by ring)),
    (cubed_of_shift hP6 (hP2 a b c) (hP2 c a b)).trans (hsc _ _ _ (by ring) (by ring) (by ring))⟩
/-- Algebraic `3`-vector cross product `x × y` in `Fin 3 → R`. -/
def crossProd3 (x y : Fin 3 → R) : Fin 3 → R
  | 0 => x 1 * y 2 - x 2 * y 1 | 1 => x 2 * y 0 - (x 0) * y 2 | 2 => (x 0) * y 1 - x 1 * y 0
/-- `crossProd3 x y` is orthogonal to both `x` and `y` under `dotProduct`. -/
theorem dotProduct_crossProd3_orthog (x y : Fin 3 → R) :
    dotProduct (crossProd3 x y) x = 0 ∧ dotProduct (crossProd3 x y) y = 0 := by
  constructor
  · simp only [dotProduct, Fin.sum_univ_three, crossProd3]
    ring
  · simp only [dotProduct, Fin.sum_univ_three, crossProd3]
    ring
/-- Submodule invariance `A *ᵥ v ∈ W` for `v ∈ W` on `R³`. -/
def IsInvSubmod3 (A : Matrix (Fin 3) (Fin 3) R) (W : Submodule R (Fin 3 → R)) : Prop :=
  ∀ v ∈ W, A *ᵥ v ∈ W
/-- Every `R`-submodule `W ⊆ R³` is invariant under every scalar matrix `scalar (Fin 3) c`. -/
theorem isInvSubmod3_scalar (c : R) (W : Submodule R (Fin 3 → R)) :
    IsInvSubmod3 (Matrix.scalar (Fin 3) c) W := fun v hv ↦ by
  rw [show Matrix.scalar (Fin 3) c *ᵥ v = c • v from vec3_ext
    (by simp [Matrix.scalar_apply, Matrix.mulVec_diagonal])
    (by simp [Matrix.scalar_apply, Matrix.mulVec_diagonal])
    (by simp [Matrix.scalar_apply, Matrix.mulVec_diagonal])]
  exact W.smul_mem c hv
/-- Existence of a simultaneous nonzero eigenvector of `A` and `B` in `R³`. -/
def HasCommonEigvec3 (A B : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∃ v : Fin 3 → R, v ≠ 0 ∧ (∃ α : R, A *ᵥ v = α • v) ∧ (∃ β : R, B *ᵥ v = β • v)
/-- Matrix-pair irreducibility on `R³`: every submodule invariant under `A` and `B` is `⊥` or
`⊤`. -/
def IsIrredPair3 (A B : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ W : Submodule R (Fin 3 → R), IsInvSubmod3 A W → IsInvSubmod3 B W → W = ⊥ ∨ W = ⊤
end IrredRing
section IrredField
variable {K : Type*} [Field K]
private theorem eq_smul_of_prop_coords {u z : Fin 3 → K} (hu : u ≠ 0)
    (h01 : (u 0) * z 1 = u 1 * z 0) (h12 : u 1 * z 2 = u 2 * z 1) (h20 : u 2 * z 0 = (u 0) * z 2) :
    ∃ c : K, z = c • u := by
  have hmul : ∀ x y w : K, x ≠ 0 → x * y = w → y = x⁻¹ * w := fun x y w hx h ↦ by
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨(z 0) * (u 0)⁻¹, vec3_ext (by simp [mul_assoc, inv_mul_cancel₀ hu0]) ?_ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, hmul _ _ _ hu0 h01]
      ring
    · rw [Pi.smul_apply, smul_eq_mul, hmul _ _ _ hu0 h20.symm]
      ring
  · push Not at hu0
    by_cases hu1 : u 1 ≠ 0
    · refine ⟨z 1 * (u 1)⁻¹, vec3_ext ?_ (by simp [mul_assoc, inv_mul_cancel₀ hu1]) ?_⟩
      · have hz0 : u 1 * z 0 = 0 := by rw [← h01, hu0, zero_mul]
        simp [hu0, (mul_eq_zero.mp hz0).resolve_left hu1]
      · rw [Pi.smul_apply, smul_eq_mul, hmul _ _ _ hu1 h12]
        ring
    · push Not at hu1
      have hu2 : u 2 ≠ 0 := fun hu2 ↦ hu (vec3_ext hu0 hu1 hu2)
      refine ⟨z 2 * (u 2)⁻¹, vec3_ext ?_ ?_ (by simp [mul_assoc, inv_mul_cancel₀ hu2])⟩
      · have hz0 : u 2 * z 0 = 0 := by rw [h20, hu0, zero_mul]
        simp [hu0, (mul_eq_zero.mp hz0).resolve_left hu2]
      · have hz1 : u 2 * z 1 = 0 := by rw [← h12, hu1, zero_mul]
        simp [hu1, (mul_eq_zero.mp hz1).resolve_left hu2]
private theorem eq_smul_crossProd3_of_orthog {x y z : Fin 3 → K}
    (hu : crossProd3 x y ≠ 0) (hzx : dotProduct z x = 0) (hzy : dotProduct z y = 0) :
    ∃ c : K, z = c • crossProd3 x y := by
  set u := crossProd3 x y
  have h01 : (u 0) * z 1 - u 1 * z 0 = y 2 * dotProduct z x - x 2 * dotProduct z y := by
    simp only [u, crossProd3, dotProduct, Fin.sum_univ_three]
    ring
  have h12 : u 1 * z 2 - u 2 * z 1 = (y 0) * dotProduct z x - (x 0) * dotProduct z y := by
    simp only [u, crossProd3, dotProduct, Fin.sum_univ_three]
    ring
  have h20 : u 2 * z 0 - (u 0) * z 2 = y 1 * dotProduct z x - x 1 * dotProduct z y := by
    simp only [u, crossProd3, dotProduct, Fin.sum_univ_three]
    ring
  rw [hzx, hzy, mul_zero, mul_zero, sub_self] at h01 h12 h20
  exact eq_smul_of_prop_coords hu (sub_eq_zero.mp h01) (sub_eq_zero.mp h12) (sub_eq_zero.mp h20)
/-- Codimension `(1, 2)` contragredient irreducibility criterion in dimension `3`: if neither
`(A, B)` nor `(Aᵀ, Bᵀ)` admits a common eigenvector in `K³`, then `(A, B)` is irreducible. -/
theorem isIrredPair3_of_no_common_eigvec {A B : Matrix (Fin 3) (Fin 3) K}
    (hAB : ¬ HasCommonEigvec3 A B) (hABt : ¬ HasCommonEigvec3 Aᵀ Bᵀ) : IsIrredPair3 A B := by
  intro W hWA hWB
  have hle : finrank K W ≤ 3 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
  rcases (by omega : finrank K W = 0 ∨ finrank K W = 1 ∨ finrank K W = 2 ∨ finrank K W = 3) with
    h0 | h1 | h2 | h3
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exfalso
    have hne : W ≠ ⊥ := fun hbot ↦ one_ne_zero (h1.symm.trans (by simp [hbot]))
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hspan_eq : Submodule.span K {v} = W := by
      apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v W).mpr hvW)
      rw [finrank_span_singleton hv0, h1]
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hWA v hvW)
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hspan_eq.symm ▸ hWB v hvW)
    exact hAB ⟨v, hv0, ⟨α, hα.symm⟩, ⟨β, hβ.symm⟩⟩
  · exfalso
    let b := Module.finBasisOfFinrankEq K W h2
    set x : Fin 3 → K := (b 0).1
    set y : Fin 3 → K := (b 1).1
    have hx0 : x ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
    have hu : crossProd3 x y ≠ 0 := fun hzero ↦ by
      obtain ⟨c, hc⟩ := eq_smul_of_prop_coords hx0 (sub_eq_zero.mp (congrFun hzero 2))
        (sub_eq_zero.mp (congrFun hzero 0)) (sub_eq_zero.mp (congrFun hzero 1))
      have hsub : b 1 = c • b 0 := Subtype.ext hc
      have hlin := linearIndependent_iff'.mp b.linearIndependent {0, 1}
        (fun i ↦ if i = 0 then -c else 1)
        (by
          rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
          simp [hsub])
      have h10 : (1 : K) = 0 := by simpa using hlin (1 : Fin 2) (by simp)
      exact one_ne_zero h10
    have horth : ∀ w ∈ W, dotProduct (crossProd3 x y) w = 0 := fun w hw ↦ by
      have hrepr := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_smul_of_tower] at hrepr
      change (b.repr ⟨w, hw⟩) 0 • x + (b.repr ⟨w, hw⟩) 1 • y = w at hrepr
      rw [← hrepr, dotProduct_add, dotProduct_smul, dotProduct_smul,
        (dotProduct_crossProd3_orthog x y).1, (dotProduct_crossProd3_orthog x y).2]
      simp
    have hadj : ∀ (M : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K),
        dotProduct (Mᵀ *ᵥ crossProd3 x y) v = dotProduct (crossProd3 x y) (M *ᵥ v) := fun M v ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    exact hABt ⟨crossProd3 x y, hu,
      eq_smul_crossProd3_of_orthog hu ((hadj A x).trans (horth _ (hWA x (b 0).2)))
        ((hadj A y).trans (horth _ (hWA y (b 1).2))),
      eq_smul_crossProd3_of_orthog hu ((hadj B x).trans (horth _ (hWB x (b 0).2)))
        ((hadj B y).trans (horth _ (hWB y (b 1).2)))⟩
  · refine Or.inr (Submodule.eq_top_of_finrank_eq ?_)
    rw [h3, Module.finrank_fin_fun]
/-- Neither `(diagMat3 a b c, permCycle3 K)` nor its transpose pair has a common eigenvector when
`a ≠ b`. -/
theorem not_hasCommonEigvec3_diag_cycle {a b c : K} (hab : a ≠ b) :
    ¬ HasCommonEigvec3 (diagMat3 a b c) (permCycle3 K) ∧
      ¬ HasCommonEigvec3 (diagMat3 a b c)ᵀ (permCycle3 K)ᵀ := by
  constructor
  · rintro ⟨v, hv0, ⟨α, hD⟩, ⟨β, hP⟩⟩
    have hp0 : v 1 = β * v 0 := by
      simpa [permCycle3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hP 0
    have hp1 : v 2 = β * v 1 := by
      simpa [permCycle3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hP 1
    have hp2 : v 0 = β * v 2 := by
      simpa [permCycle3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hP 2
    have hv0_ne : v 0 ≠ 0 := fun hz0 ↦
      hv0 (vec3_ext hz0 (by simp [hp0, hz0]) (by simp [hp1, hp0, hz0]))
    have hv1_ne : v 1 ≠ 0 := fun hz1 ↦ hv0_ne (by simp [hp2, hp1, hz1])
    have ha : a * v 0 = α * v 0 := by simpa [diagMat3, Matrix.mulVec_diagonal] using congrFun hD 0
    have hb : b * v 1 = α * v 1 := by simpa [diagMat3, Matrix.mulVec_diagonal] using congrFun hD 1
    exact hab ((mul_right_cancel₀ hv0_ne ha).trans (mul_right_cancel₀ hv1_ne hb).symm)
  · rintro ⟨v, hv0, ⟨α, hD⟩, ⟨β, hP⟩⟩
    have hp0 : v 2 = β * v 0 := by
      simpa [permCycle3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hP 0
    have hp1 : v 0 = β * v 1 := by
      simpa [permCycle3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hP 1
    have hp2 : v 1 = β * v 2 := by
      simpa [permCycle3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hP 2
    have hv0_ne : v 0 ≠ 0 := fun hz0 ↦
      hv0 (vec3_ext hz0 (by simp [hp2, hp0, hz0]) (by simp [hp0, hz0]))
    have hv1_ne : v 1 ≠ 0 := fun hz1 ↦ hv0_ne (by simp [hp1, hz1])
    have ha : a * v 0 = α * v 0 := by
      simpa [diagMat3, Matrix.diagonal_transpose, Matrix.mulVec_diagonal] using congrFun hD 0
    have hb : b * v 1 = α * v 1 := by
      simpa [diagMat3, Matrix.diagonal_transpose, Matrix.mulVec_diagonal] using congrFun hD 1
    exact hab ((mul_right_cancel₀ hv0_ne ha).trans (mul_right_cancel₀ hv1_ne hb).symm)
/-- A diagonal matrix `diagMat3 a b c` with `a ≠ b` and `permCycle3 K` act irreducibly on `K³`. -/
theorem isIrredPair3_diag_cycle {a b c : K} (hab : a ≠ b) :
    IsIrredPair3 (diagMat3 a b c) (permCycle3 K) :=
  isIrredPair3_of_no_common_eigvec (not_hasCommonEigvec3_diag_cycle hab).1
    (not_hasCommonEigvec3_diag_cycle hab).2
private theorem diag_quad_identity (a b c u v w e₀ e₁ e₂ : K)
    (h0 : u * 1 - v * a + a ^ 2 = w * e₀) (h1 : u * 1 - v * b + b ^ 2 = w * e₁)
    (h2 : u * 1 - v * c + c ^ 2 = w * e₂) :
    u • (1 : Matrix (Fin 3) (Fin 3) K) - v • diagMat3 a b c +
      diagMat3 (a ^ 2) (b ^ 2) (c ^ 2) = w • diagMat3 e₀ e₁ e₂ :=
  Matrix.ext fun
    | 0, 0 => by simpa [diagMat3] using h0
    | 1, 1 => by simpa [diagMat3] using h1
    | 2, 2 => by simpa [diagMat3] using h2
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => by simp [diagMat3]
private theorem mem_span_lagrange_shift {a b c : K} (u v w e₀ e₁ e₂ : K)
    {S : Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (hg : ∀ r s : Fin 3, diagMat3 a b c ^ (r : ℕ) * permCycle3 K ^ (s : ℕ) ∈ S)
    (hd : u • (1 : Matrix (Fin 3) (Fin 3) K) - v • diagMat3 a b c +
      diagMat3 (a ^ 2) (b ^ 2) (c ^ 2) = w • diagMat3 e₀ e₁ e₂)
    (hw : w ≠ 0) (s : Fin 3) :
    diagMat3 e₀ e₁ e₂ * permCycle3 K ^ (s : ℕ) ∈ S := by
  have hcomb : w⁻¹ • (u • (diagMat3 a b c ^ (0 : ℕ) * permCycle3 K ^ (s : ℕ)) -
      v • (diagMat3 a b c ^ (1 : ℕ) * permCycle3 K ^ (s : ℕ)) +
      (diagMat3 a b c ^ (2 : ℕ) * permCycle3 K ^ (s : ℕ))) =
      diagMat3 e₀ e₁ e₂ * permCycle3 K ^ (s : ℕ) := by
    have hmul : (u • (1 : Matrix (Fin 3) (Fin 3) K) - v • diagMat3 a b c +
        diagMat3 (a ^ 2) (b ^ 2) (c ^ 2)) * permCycle3 K ^ (s : ℕ) =
        u • (diagMat3 a b c ^ (0 : ℕ) * permCycle3 K ^ (s : ℕ)) -
          v • (diagMat3 a b c ^ (1 : ℕ) * permCycle3 K ^ (s : ℕ)) +
          (diagMat3 a b c ^ (2 : ℕ) * permCycle3 K ^ (s : ℕ)) := by
      simp [Matrix.sub_mul, Matrix.add_mul]
    rw [← hmul, hd, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hw, one_smul]
  rw [← hcomb]
  exact S.smul_mem _ (S.add_mem (S.sub_mem (S.smul_mem _ (hg 0 s)) (S.smul_mem _ (hg 1 s)))
    (hg 2 s))
/-- Explicit Burnside matrix spanning: when `a, b, c ∈ K` are pairwise distinct, the nine products
`{(diagMat3 a b c)^r * (permCycle3 K)^s : r, s ∈ Fin 3}` span all of `M₃(K)`. -/
theorem span_diag_cycle_eq_top {a b c : K} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Submodule.span K
        (Set.range fun rs : Fin 3 × Fin 3 ↦
          diagMat3 a b c ^ (rs.1 : ℕ) * permCycle3 K ^ (rs.2 : ℕ)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun M ↦ ?_
  set S := Submodule.span K
    (Set.range fun rs : Fin 3 × Fin 3 ↦ diagMat3 a b c ^ (rs.1 : ℕ) * permCycle3 K ^ (rs.2 : ℕ))
  have hg : ∀ r s : Fin 3, diagMat3 a b c ^ (r : ℕ) * permCycle3 K ^ (s : ℕ) ∈ S :=
    fun r s ↦ Submodule.subset_span ⟨(r, s), rfl⟩
  have hE0 := mem_span_lagrange_shift (b * c) (b + c) ((a - b) * (a - c)) 1 0 0 hg
    (diag_quad_identity _ _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring))
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac))
  have hE1 := mem_span_lagrange_shift (a * c) (a + c) ((b - a) * (b - c)) 0 1 0 hg
    (diag_quad_identity _ _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring))
    (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc))
  have hE2 := mem_span_lagrange_shift (a * b) (a + b) ((c - a) * (c - b)) 0 0 1 hg
    (diag_quad_identity _ _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring))
    (mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm))
  have hdecomp : M =
      M 0 0 • ((diagMat3 (1 : K) 0 0) * permCycle3 K ^ (0 : ℕ)) +
      M 0 1 • ((diagMat3 (1 : K) 0 0) * permCycle3 K ^ (1 : ℕ)) +
      M 0 2 • ((diagMat3 (1 : K) 0 0) * permCycle3 K ^ (2 : ℕ)) +
      M 1 1 • ((diagMat3 (0 : K) 1 0) * permCycle3 K ^ (0 : ℕ)) +
      M 1 2 • ((diagMat3 (0 : K) 1 0) * permCycle3 K ^ (1 : ℕ)) +
      M 1 0 • ((diagMat3 (0 : K) 1 0) * permCycle3 K ^ (2 : ℕ)) +
      M 2 2 • ((diagMat3 (0 : K) 0 1) * permCycle3 K ^ (0 : ℕ)) +
      M 2 0 • ((diagMat3 (0 : K) 0 1) * permCycle3 K ^ (1 : ℕ)) +
      M 2 1 • ((diagMat3 (0 : K) 0 1) * permCycle3 K ^ (2 : ℕ)) := Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, diagMat3, permCycle3]
  rw [hdecomp]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (S.add_mem (S.add_mem (S.smul_mem _ (hE0 0)) (S.smul_mem _ (hE0 1)))
      (S.smul_mem _ (hE0 2))) (S.smul_mem _ (hE1 0))) (S.smul_mem _ (hE1 1)))
    (S.smul_mem _ (hE1 2))) (S.smul_mem _ (hE2 0))) (S.smul_mem _ (hE2 1)))
    (S.smul_mem _ (hE2 2))
private theorem eq_zero_of_mul_eq_of_ne {x y z : K} (hxy : x ≠ y) (h : x * z = z * y) : z = 0 := by
  have hid : (x - y) * z = x * z - z * y := by ring
  rw [h, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_left (sub_ne_zero.mpr hxy)
/-- Scalar centralizer rigidity of `(diagMat3 a b c, permCycle3 K)` for pairwise distinct
`a, b, c`. -/
theorem eq_scalar_of_comm_diag_cycle {a b c : K} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {X : Matrix (Fin 3) (Fin 3) K} (hD : diagMat3 a b c * X = X * diagMat3 a b c)
    (hP : permCycle3 K * X = X * permCycle3 K) : ∃ r : K, X = Matrix.scalar (Fin 3) r := by
  have hoff : ∀ i j : Fin 3, diagVec3 a b c i * X i j = X i j * diagVec3 a b c j := fun i j ↦ by
    simpa [diagMat3, Matrix.diagonal_mul, Matrix.mul_diagonal] using congrFun (congrFun hD i) j
  have hd01 : X 1 1 = X 0 0 := by
    simpa [permCycle3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hP 0) 1
  have hd12 : X 2 2 = X 1 1 := by
    simpa [permCycle3, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hP 1) 2
  exact ⟨X 0 0, Matrix.ext fun
    | 0, 0 => by simp [Matrix.scalar_apply] | 1, 1 => by simp [Matrix.scalar_apply, hd01]
    | 2, 2 => by simp [Matrix.scalar_apply, hd12, hd01]
    | 0, 1 => by simp [Matrix.scalar_apply, eq_zero_of_mul_eq_of_ne hab (hoff 0 1)]
    | 0, 2 => by simp [Matrix.scalar_apply, eq_zero_of_mul_eq_of_ne hac (hoff 0 2)]
    | 1, 0 => by simp [Matrix.scalar_apply, eq_zero_of_mul_eq_of_ne hab.symm (hoff 1 0)]
    | 1, 2 => by simp [Matrix.scalar_apply, eq_zero_of_mul_eq_of_ne hbc (hoff 1 2)]
    | 2, 0 => by simp [Matrix.scalar_apply, eq_zero_of_mul_eq_of_ne hac.symm (hoff 2 0)]
    | 2, 1 => by simp [Matrix.scalar_apply, eq_zero_of_mul_eq_of_ne hbc.symm (hoff 2 1)]⟩
end IrredField
/-! ### 3. Thorne–BLGGT Adequacy Criterion in Dimension `3` -/
section AdequacyLinear
/-- Guralnick–Herzig–Taylor–Thorne adequacy prime threshold `2 * (d + 1)`. -/
def adequacyPrimeThreshold (d : ℕ) : ℕ := 2 * (d + 1)
@[scoped simp] theorem adequacyPrimeThreshold_three : adequacyPrimeThreshold 3 = 8 := rfl
/-- A prime `p` exceeds `adequacyPrimeThreshold 3 = 8` iff `11 ≤ p`, forcing coprime orders. -/
theorem prime_gt_threshold3_iff {p : ℕ} (hp : p.Prime) :
    (adequacyPrimeThreshold 3 < p ↔ 11 ≤ p) ∧
      (∀ d cardH : ℕ, adequacyPrimeThreshold d < p → 0 < cardH →
        cardH ≤ adequacyPrimeThreshold d → Nat.Coprime p cardH) := by
  refine ⟨⟨fun hgt ↦ ?_, fun h11 ↦ ?_⟩, fun d cardH hgt hpos hle ↦
    Nat.coprime_of_lt_prime (Nat.pos_iff_ne_zero.mp hpos) (lt_of_le_of_lt hle hgt) hp⟩
  · simp only [adequacyPrimeThreshold] at hgt
    by_contra hlt
    rcases (by omega : p = 9 ∨ p = 10) with rfl | rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  · simp only [adequacyPrimeThreshold]
    omega
/-- Traceless `3 × 3` matrix submodule `𝔰𝔩₃(R) = {X ∈ M₃(R) : tr(X) = 0}`. -/
def tracelessSubmod3 (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) :=
  ⟨⟨⟨{X | X.trace = 0}, fun {X Y} hx hy ↦ by
    change (X + Y).trace = 0
    rw [Matrix.trace_add, hx, hy, add_zero]⟩, Matrix.trace_zero (Fin 3) R⟩, fun c {X} hx ↦ by
    change (c • X).trace = 0
    rw [Matrix.trace_smul, hx, smul_zero]⟩
@[scoped simp] theorem mem_tracelessSubmod3_iff {R : Type*} [CommRing R]
    {X : Matrix (Fin 3) (Fin 3) R} : X ∈ tracelessSubmod3 R ↔ X.trace = 0 := Iff.rfl
/-- Every matrix commutator `X * Y - Y * X` lies in `tracelessSubmod3 R`. -/
theorem commutator_mem_tracelessSubmod3 {R : Type*} [CommRing R]
    (X Y : Matrix (Fin 3) (Fin 3) R) : X * Y - Y * X ∈ tracelessSubmod3 R := by
  rw [mem_tracelessSubmod3_iff, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
/-- Explicit `R`-linear isomorphism `Matrix (Fin 3) (Fin 3) R ≃ₗ[R] (Fin 9 → R)`. -/
def mat3EquivFin9 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R ≃ₗ[R] (Fin 9 → R) where
  toFun M
    | 0 => M 0 0 | 1 => M 0 1 | 2 => M 0 2 | 3 => M 1 0 | 4 => M 1 1
    | 5 => M 1 2 | 6 => M 2 0 | 7 => M 2 1 | 8 => M 2 2
  map_add' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  map_smul' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  invFun v := Matrix.of fun
    | 0, 0 => v 0 | 0, 1 => v 1 | 0, 2 => v 2 | 1, 0 => v 3 | 1, 1 => v 4
    | 1, 2 => v 5 | 2, 0 => v 6 | 2, 1 => v 7 | 2, 2 => v 8
  left_inv _ := Matrix.ext fun
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  right_inv _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
/-- Explicit `R`-linear isomorphism `tracelessSubmod3 R ≃ₗ[R] (Fin 8 → R)`. -/
def tracelessEquivFin8 (R : Type*) [CommRing R] : tracelessSubmod3 R ≃ₗ[R] (Fin 8 → R) where
  toFun X
    | 0 => X.1 0 0 | 1 => X.1 0 1 | 2 => X.1 0 2 | 3 => X.1 1 0
    | 4 => X.1 1 1 | 5 => X.1 1 2 | 6 => X.1 2 0 | 7 => X.1 2 1
  map_add' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  map_smul' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  invFun v := ⟨Matrix.of fun
    | 0, 0 => v 0 | 0, 1 => v 1 | 0, 2 => v 2 | 1, 0 => v 3 | 1, 1 => v 4
    | 1, 2 => v 5 | 2, 0 => v 6 | 2, 1 => v 7 | 2, 2 => -(v 0 + v 4), by
    rw [mem_tracelessSubmod3_iff, Matrix.trace, Fin.sum_univ_three]
    simp [Matrix.diag_apply, Matrix.of_apply]⟩
  left_inv X := Subtype.ext <| by
    have htr : (X.1 0 0 + X.1 1 1) + X.1 2 2 = 0 := by
      have hx := X.2
      rw [mem_tracelessSubmod3_iff, Matrix.trace, Fin.sum_univ_three] at hx
      exact hx
    exact Matrix.ext fun
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 => rfl
      | 2, 2 => (eq_neg_of_add_eq_zero_right htr).symm
  right_inv _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
/-- Coordinate action of `mat3EquivFin9 R` and `(tracelessEquivFin8 R).symm`. -/
theorem mat3EquivFin9_and_tracelessEquivFin8_coords {R : Type*} [CommRing R] (v : Fin 8 → R) :
    mat3EquivFin9 R 1 0 = 1 ∧ mat3EquivFin9 R 1 4 = 1 ∧
      ((tracelessEquivFin8 R).symm v).1 2 2 = -(v 0 + v 4) := ⟨rfl, rfl, rfl⟩
/-- Over any field `K`, `M₃(K)` has dimension `9` and `tracelessSubmod3 K` has dimension `8`. -/
theorem finrank_mat3_and_traceless (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    finrank K (Matrix (Fin 3) (Fin 3) K) = 9 ∧ finrank K (tracelessSubmod3 K) = 8 ∧
      finrank (ZMod p) (tracelessSubmod3 (ZMod p)) = 8 :=
  ⟨(mat3EquivFin9 K).finrank_eq.trans (Module.finrank_fin_fun K),
    (tracelessEquivFin8 K).finrank_eq.trans (Module.finrank_fin_fun K),
    (tracelessEquivFin8 (ZMod p)).finrank_eq.trans (Module.finrank_fin_fun (ZMod p))⟩
/-- Symmetric trace pairing `(X, Y) ↦ tr(X * Y)` on `M₃(R)`. -/
def tracePairing3 (R : Type*) [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) : R := (X * Y).trace
/-- Symmetry `tracePairing3 R X Y = tracePairing3 R Y X`. -/
theorem tracePairing3_symm {R : Type*} [CommRing R] (X Y : Matrix (Fin 3) (Fin 3) R) :
    tracePairing3 R X Y = tracePairing3 R Y X := Matrix.trace_mul_comm X Y
/-- When `(3 : K) ≠ 0`, `M₃(K) = K · I₃ ⊕ 𝔰𝔩₃(K)` and `tracePairing3 K` is nondegenerate on
`tracelessSubmod3 K`. -/
theorem tracePairing3_nondeg_and_decomp {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    Submodule.span K {(1 : Matrix (Fin 3) (Fin 3) K)} ⊓ tracelessSubmod3 K = ⊥ ∧
      Submodule.span K {(1 : Matrix (Fin 3) (Fin 3) K)} ⊔ tracelessSubmod3 K = ⊤ ∧
      (∀ X ∈ tracelessSubmod3 K,
        (∀ Y ∈ tracelessSubmod3 K, tracePairing3 K X Y = 0) → X = 0) := by
  have hproj : ∀ Z : Matrix (Fin 3) (Fin 3) K,
      Z - (Z.trace * (3 : K)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) K) ∈ tracelessSubmod3 K := fun Z ↦ by
    rw [mem_tracelessSubmod3_iff, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ h3, mul_one, sub_self]
  refine ⟨?_, Submodule.eq_top_iff'.mpr fun X ↦ ?_, fun X hXtr horth ↦ ?_⟩
  · rw [eq_bot_iff]
    rintro X ⟨hspan, htr⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    change (c • (1 : Matrix (Fin 3) (Fin 3) K)).trace = 0 at htr
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [Nat.cast_ofNat, smul_eq_mul] at htr
    simp [(mul_eq_zero.mp htr).resolve_right h3]
  · set c : K := X.trace * (3 : K)⁻¹
    rw [show X = c • (1 : Matrix (Fin 3) (Fin 3) K) + (X - c • 1) by abel]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) (hproj X)
  · have hall : ∀ Z : Matrix (Fin 3) (Fin 3) K, tracePairing3 K X Z = 0 := fun Z ↦ by
      set c : K := Z.trace * (3 : K)⁻¹
      rw [show Z = c • (1 : Matrix (Fin 3) (Fin 3) K) + (Z - c • 1) by abel, tracePairing3,
        Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        mem_tracelessSubmod3_iff.mp hXtr, smul_zero, zero_add]
      exact horth _ (hproj Z)
    let E : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) K :=
      fun j i ↦ Matrix.of fun r s ↦ if r = j ∧ s = i then 1 else 0
    have hev : ∀ i j : Fin 3, X i j = tracePairing3 K X (E j i) := fun
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by
        simp [E, tracePairing3, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
    exact Matrix.ext fun i j ↦ (hev i j).trans (hall (E j i))
/-- Coprime-order semisimplicity in `GL₃(𝔽_p)`: `g ^ m = 1` for some `m > 0` coprime to `p`. -/
def IsCoprimeSemisimple3 (p : ℕ) (g : Matrix (Fin 3) (Fin 3) (ZMod p)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Nat.Coprime p m ∧ g ^ m = 1
/-- Concrete adequacy predicate for `H ⊆ GL₃(𝔽_p)` in dimension `3`. -/
def IsAdequateSet3 (p : ℕ) (H : Set (Matrix (Fin 3) (Fin 3) (ZMod p))) : Prop :=
  (3 : ZMod p) ≠ 0 ∧ (∀ g ∈ H, IsUnit g.det) ∧
    (∀ X ∈ tracelessSubmod3 (ZMod p), (∀ g ∈ H, g * X = X * g) → X = 0) ∧
    Submodule.span (ZMod p)
      {g : Matrix (Fin 3) (Fin 3) (ZMod p) | g ∈ H ∧ IsCoprimeSemisimple3 p g} = ⊤
/-- Vanishing of adjoint coinvariants on `𝔰𝔩₃(𝔽_p)` under `IsAdequateSet3 p H`. -/
theorem traceless_coinvariants_vanish {p : ℕ} [Fact p.Prime]
    {H : Set (Matrix (Fin 3) (Fin 3) (ZMod p))} (hAd : IsAdequateSet3 p H)
    (φ : Matrix (Fin 3) (Fin 3) (ZMod p) →ₗ[ZMod p] ZMod p)
    (hcomm : ∀ g ∈ H, ∀ X ∈ tracelessSubmod3 (ZMod p), φ (g * X - X * g) = 0) :
    ∀ X ∈ tracelessSubmod3 (ZMod p), φ X = 0 := by
  let Eij : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod p) :=
    fun i j ↦ Matrix.of fun r s ↦ if r = i ∧ s = j then 1 else 0
  let Zraw : Matrix (Fin 3) (Fin 3) (ZMod p) := Matrix.of fun i j ↦ φ (Eij j i)
  have hrep : ∀ Y : Matrix (Fin 3) (Fin 3) (ZMod p), φ Y = tracePairing3 (ZMod p) Zraw Y :=
    fun Y ↦ by
      have hY : Y = ∑ i : Fin 3, ∑ j : Fin 3, Y i j • Eij i j := Matrix.ext fun
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => by
          simp [Fin.sum_univ_three, Eij]
      have hlhs : φ Y = ∑ i : Fin 3, ∑ j : Fin 3, Y i j * φ (Eij i j) := by
        conv_lhs => rw [hY]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [hlhs, tracePairing3, Matrix.trace]
      simp only [Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply, Zraw, Matrix.of_apply]
      ring
  set c : ZMod p := Zraw.trace * (3 : ZMod p)⁻¹
  let Z₀ : Matrix (Fin 3) (Fin 3) (ZMod p) := Zraw - c • 1
  have hZ₀tr : Z₀ ∈ tracelessSubmod3 (ZMod p) := by
    rw [mem_tracelessSubmod3_iff, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    simp only [c, Nat.cast_ofNat, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ hAd.1, mul_one, sub_self]
  have hZ₀zero : Z₀ = 0 := hAd.2.2.1 Z₀ hZ₀tr fun g hg ↦ by
    have hzero : Z₀ * g - g * Z₀ = 0 :=
      (tracePairing3_nondeg_and_decomp hAd.1).2.2 (Z₀ * g - g * Z₀)
        (commutator_mem_tracelessSubmod3 Z₀ g) fun X hX ↦ by
          rw [show Z₀ * g - g * Z₀ = Zraw * g - g * Zraw by
            simp [Z₀, Matrix.sub_mul, Matrix.mul_sub]]
          have hc := hcomm g hg X hX
          rw [hrep] at hc
          refine (?_ : tracePairing3 (ZMod p) (Zraw * g - g * Zraw) X =
            tracePairing3 (ZMod p) Zraw (g * X - X * g)).trans hc
          unfold tracePairing3
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
            Matrix.mul_assoc Zraw g X]
          congr 1
          rw [Matrix.trace_mul_comm (g * Zraw) X, ← Matrix.mul_assoc X g Zraw,
            Matrix.trace_mul_comm (X * g) Zraw]
    exact (sub_eq_zero.mp hzero).symm
  intro X hX
  rw [hrep X, sub_eq_zero.mp hZ₀zero, tracePairing3, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, mem_tracelessSubmod3_iff.mp hX, smul_zero]
/-- Concrete cyclic-monomial torus subgroup `monomialToricSet3 p ⊆ GL₃(𝔽_p)`. -/
def monomialToricSet3 (p : ℕ) : Set (Matrix (Fin 3) (Fin 3) (ZMod p)) :=
  {g | ∃ a b c : ZMod p, IsUnit (a * b * c) ∧
    ∃ s : Fin 3, g = diagMat3 a b c * permCycle3 (ZMod p) ^ (s : ℕ)}
/-- Identity membership and determinant invertibility in `monomialToricSet3 p`. -/
theorem one_mem_and_det_monomialToricSet3 (p : ℕ) [Fact p.Prime] :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) ∈ monomialToricSet3 p ∧
      ∀ g ∈ monomialToricSet3 p, IsUnit g.det := by
  refine ⟨⟨1, 1, 1, by simp, 0, by simp⟩, ?_⟩
  rintro g ⟨a, b, c, habc, s, rfl⟩
  rw [Matrix.det_mul, (det_and_trace_diagMat3 a b c).1, Matrix.det_pow,
    (permCycle3_props (R := ZMod p)).2.1, one_pow, mul_one]
  exact habc
/-- Every element of `monomialToricSet3 p` has coprime semisimple order dividing `3 * (p - 1)`. -/
theorem isCoprimeSemisimple3_of_mem_monomial {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {g : Matrix (Fin 3) (Fin 3) (ZMod p)} (hg : g ∈ monomialToricSet3 p) :
    IsCoprimeSemisimple3 p g := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, b, c, habc, s, rfl⟩ := hg
  refine ⟨3 * (p - 1), by omega, Nat.Coprime.mul_right
    (Nat.coprime_of_lt_prime (by decide) (by omega) hp)
    (Nat.coprime_of_lt_prime (by omega) (by omega) hp), ?_⟩
  have hcube : (diagMat3 a b c * permCycle3 (ZMod p) ^ (s : ℕ)) ^ 3 =
      diagMat3 (a ^ 3) (b ^ 3) (c ^ 3) ∨
      (diagMat3 a b c * permCycle3 (ZMod p) ^ (s : ℕ)) ^ 3 = (a * b * c) • 1 := by
    fin_cases s
    · exact Or.inl (by simp)
    · exact Or.inr (by simpa using (diagMat3_mul_permCycle3_cubed a b c).1)
    · exact Or.inr (by simpa using (diagMat3_mul_permCycle3_cubed a b c).2)
  rw [pow_mul]
  rcases hcube with hdiag | hscal
  · rw [hdiag, diagMat3_pow]
    have habc0 : a * b * c ≠ 0 := IsUnit.ne_zero habc
    rw [ZMod.pow_card_sub_one_eq_one (pow_ne_zero 3 fun ha ↦ habc0 (by simp [ha])),
      ZMod.pow_card_sub_one_eq_one (pow_ne_zero 3 fun hb ↦ habc0 (by simp [hb])),
      ZMod.pow_card_sub_one_eq_one (pow_ne_zero 3 fun hc ↦ habc0 (by simp [hc])), diagMat3_one]
  · rw [hscal, smul_pow, one_pow, ZMod.pow_card_sub_one_eq_one (IsUnit.ne_zero habc), one_smul]
private theorem zmod_units_distinct_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 0 ∧
      ((1 : ZMod p) ≠ 2 ∧ (2 : ZMod p) ≠ 3 ∧ (1 : ZMod p) ≠ 3) := by
  have h3 : (3 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0))
    omega
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0))
    omega
  refine ⟨h3, h2, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hsub : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr heq.symm
    norm_num at hsub
  · have hsub : (3 : ZMod p) - 2 = 0 := sub_eq_zero.mpr heq.symm
    norm_num at hsub
  · have hsub : (3 : ZMod p) - 1 = 0 := sub_eq_zero.mpr heq.symm
    exact h2 ((by norm_num : (3 : ZMod p) - 1 = 2) ▸ hsub)
/-- Full adequacy of `monomialToricSet3 p` over `𝔽_p` whenever `adequacyPrimeThreshold 3 < p`. -/
theorem isAdequateSet3_monomialToricSet3 {p : ℕ} [Fact p.Prime]
    (hp : adequacyPrimeThreshold 3 < p) : IsAdequateSet3 p (monomialToricSet3 p) := by
  have hp5 : 5 ≤ p := by
    simp only [adequacyPrimeThreshold] at hp
    omega
  obtain ⟨h3, h2, h12, h23, h13⟩ := zmod_units_distinct_of_ge_five hp5
  have h23u : IsUnit ((1 : ZMod p) * 2 * 3) :=
    IsUnit.mul (IsUnit.mul isUnit_one (Ne.isUnit h2)) (Ne.isUnit h3)
  have hD_mem : diagMat3 (1 : ZMod p) 2 3 ∈ monomialToricSet3 p := ⟨1, 2, 3, h23u, 0, by simp⟩
  have hP_mem : permCycle3 (ZMod p) ∈ monomialToricSet3 p := ⟨1, 1, 1, by simp, 1, by simp⟩
  refine ⟨h3, (one_mem_and_det_monomialToricSet3 p).2, fun X hXtr hcomm ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := eq_scalar_of_comm_diag_cycle h12 h23 h13 (hcomm _ hD_mem) (hcomm _ hP_mem)
    rw [hr, mem_tracelessSubmod3_iff, Matrix.trace, Fin.sum_univ_three] at hXtr
    simp only [Matrix.diag_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hXtr
    have h3r : (3 : ZMod p) * r = 0 := (by ring : (3 : ZMod p) * r = r + r + r).trans hXtr
    simp [hr, (mul_eq_zero.mp h3r).resolve_left h3]
  · rw [eq_top_iff, ← span_diag_cycle_eq_top h12 h23 h13]
    apply Submodule.span_mono
    rintro _ ⟨⟨r, s⟩, rfl⟩
    have hmem : diagMat3 (1 : ZMod p) 2 3 ^ (r : ℕ) * permCycle3 (ZMod p) ^ (s : ℕ) ∈
        monomialToricSet3 p := by
      refine ⟨1 ^ (r : ℕ), 2 ^ (r : ℕ), 3 ^ (r : ℕ), ?_, s, by rw [diagMat3_pow]⟩
      rw [← mul_pow, ← mul_pow]
      exact IsUnit.pow (r : ℕ) h23u
    exact ⟨hmem, isCoprimeSemisimple3_of_mem_monomial hp5 hmem⟩
end AdequacyLinear
/-! ### 4. Larsen's Density-One Maximality and Dirichlet Natural Density Calculus -/
section LarsenDensity
/-- Pure-data specification of a `3`-dimensional compatible Galois representation family. -/
structure CompatibleGalSpec3 where
  /-- Linear Frobenius trace `t₁(p)` at prime `p`. -/
  frobTrace1 : ℕ → ℤ
  /-- Exterior-square Frobenius trace `t₂(p)` at prime `p`. -/
  frobTrace2 : ℕ → ℤ
  /-- Frobenius determinant `d₃(p)` at prime `p`. -/
  frobDet3 : ℕ → ℤ
  /-- Finite set of ramified primes of the compatible family. -/
  badPrimes : Finset ℕ
  /-- Lowest Hodge–Tate weight `h₁`. -/
  hodgeLow : ℤ
  /-- Middle Hodge–Tate weight `h₂`. -/
  hodgeMid : ℤ
  /-- Highest Hodge–Tate weight `h₃`. -/
  hodgeHigh : ℤ
  /-- Connected-component index `m_conn` of algebraic monodromy. -/
  connCompIdx : ℕ
  /-- Rank of the compatible family (`3` for `GL₃`-type systems). -/
  galRank : ℕ
/-- Pure-data Larsen monodromy and residual reduction specification over `CompatibleGalSpec3`. -/
structure LarsenMonodromySpec3 where
  /-- Underlying `3`-dimensional compatible Galois specification. -/
  baseSpec : CompatibleGalSpec3
  /-- Crystalline comparison prime cutoff `B₀`. -/
  crysCutoff : ℕ
  /-- First residual diagonal eigenvalue `a(ℓ) ∈ ℤ` realized at prime `ℓ`. -/
  resDiag1 : ℕ → ℤ
  /-- Second residual diagonal eigenvalue `b(ℓ) ∈ ℤ` realized at prime `ℓ`. -/
  resDiag2 : ℕ → ℤ
  /-- Third residual diagonal eigenvalue `c(ℓ) ∈ ℤ` realized at prime `ℓ`. -/
  resDiag3 : ℕ → ℤ
  /-- Nonzero indicator (`maxIndicator ℓ ≠ 0`) on Larsen's hypersurface-avoidance prime locus. -/
  maxIndicator : ℕ → ℕ
/-- Concrete Frobenius polynomial `1 - t₁(p) X + t₂(p) X² - d₃(p) X³ ∈ R[X]` of `S` at `p`. -/
noncomputable def specFrobPoly3 (R : Type*) [CommRing R]
    (S : CompatibleGalSpec3) (p : ℕ) : R[X] :=
  1 - C (S.frobTrace1 p : R) * X + C (S.frobTrace2 p : R) * X ^ 2 - C (S.frobDet3 p : R) * X ^ 3
/-- If `g ∈ M₃(R)` matches the Frobenius invariants of `S` at `p`, `revCharPoly3 g` equals
`specFrobPoly3 R S p`. -/
theorem revCharPoly3_eq_specFrobPoly3 {R : Type*} [CommRing R]
    (S : CompatibleGalSpec3) (p : ℕ) (g : Matrix (Fin 3) (Fin 3) R)
    (ht1 : g.trace = (S.frobTrace1 p : R)) (ht2 : extSqTrace3 g = (S.frobTrace2 p : R))
    (hd3 : g.det = (S.frobDet3 p : R)) : revCharPoly3 g = specFrobPoly3 R S p := by
  rw [revCharPoly3_eq_cubic, ht1, ht2, hd3, specFrobPoly3]
/-- Counting function `|S ∩ [1, N]|` of `S ⊆ ℕ` up to `N`. -/
noncomputable def countUpTo (S : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (· ∈ S)).card
/-- Total prime counting function `|{p ∈ [1, N] : p.Prime}|`. -/
def primeCountAll (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter Nat.Prime).card
/-- Subset prime counting function `|{p ∈ [1, N] : p.Prime ∧ p ∈ S}|`. -/
noncomputable def primeCountUpTo (S : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∈ S)).card
/-- Pure-addition inclusion-exclusion inequality `|S₁ ∩ [1, N]| + |S₂ ∩ [1, N]| ≤ |S₁ ∩ S₂| + N`. -/
theorem countUpTo_inter_add_ge (S₁ S₂ : Set ℕ) (N : ℕ) :
    countUpTo S₁ N + countUpTo S₂ N ≤ countUpTo (S₁ ∩ S₂) N + N := by
  classical
  let F₁ := (Finset.Icc 1 N).filter (· ∈ S₁)
  let F₂ := (Finset.Icc 1 N).filter (· ∈ S₂)
  have hc1 : countUpTo S₁ N = F₁.card := congrArg Finset.card (Finset.ext fun x ↦ by simp [F₁])
  have hc2 : countUpTo S₂ N = F₂.card := congrArg Finset.card (Finset.ext fun x ↦ by simp [F₂])
  have hc12 : countUpTo (S₁ ∩ S₂) N = (F₁ ∩ F₂).card :=
    congrArg Finset.card (Finset.ext fun x ↦ by simp [F₁, F₂, and_left_comm, and_assoc])
  have hunion : (F₁ ∪ F₂).card ≤ N :=
    (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans (by simp)
  have hie := Finset.card_inter_add_card_union F₁ F₂
  omega
/-- Pure-addition prime inclusion-exclusion `π_{S₁}(N) + π_{S₂}(N) ≤ π_{S₁ ∩ S₂}(N) + π(N)`. -/
theorem primeCountUpTo_inter_add_ge (S₁ S₂ : Set ℕ) (N : ℕ) :
    primeCountUpTo S₁ N + primeCountUpTo S₂ N ≤
      primeCountUpTo (S₁ ∩ S₂) N + primeCountAll N := by
  classical
  let F₁ := (Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∈ S₁)
  let F₂ := (Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∈ S₂)
  have hc1 : primeCountUpTo S₁ N = F₁.card :=
    congrArg Finset.card (Finset.ext fun x ↦ by simp [F₁])
  have hc2 : primeCountUpTo S₂ N = F₂.card :=
    congrArg Finset.card (Finset.ext fun x ↦ by simp [F₂])
  have hc12 : primeCountUpTo (S₁ ∩ S₂) N = (F₁ ∩ F₂).card :=
    congrArg Finset.card (Finset.ext fun x ↦ by
      simp only [F₁, F₂, Finset.mem_inter, Finset.mem_filter, Set.mem_inter_iff]
      tauto)
  have hunion : (F₁ ∪ F₂).card ≤ primeCountAll N := Finset.card_le_card fun x hx ↦ by
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter] at hx ⊢
    exact hx.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)
  have hie := Finset.card_inter_add_card_union F₁ F₂
  omega
/-- Monotonicity and unboundedness of `primeCountAll` via Euclid's infinitude of primes. -/
theorem primeCountAll_mono_and_unbounded :
    (∀ M N : ℕ, M ≤ N → primeCountAll M ≤ primeCountAll N) ∧
      (∀ k : ℕ, ∃ N : ℕ, k ≤ primeCountAll N) := by
  refine ⟨fun M N hMN ↦ Finset.card_le_card fun p hp ↦ ?_, fun k ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hMN⟩, hp.2⟩
  · induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
      have hlt : primeCountAll N < primeCountAll p := Finset.card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
          exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩, fun heq ↦ by
          have hp_in : p ∈ (Finset.Icc 1 p).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hp⟩
          rw [← heq] at hp_in
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp_in
          omega⟩
      exact ⟨p, by omega⟩
/-- Asymptotic relative prime density `1`: eventually `(1 - ε) * π(N) ≤ π_S(N)` for all `ε > 0`. -/
def HasPrimeDensity1 (S : Set ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (1 - ε) * (primeCountAll N : ℚ) ≤ (primeCountUpTo S N : ℚ)
/-- `Set.univ` has prime density `1`, and `HasPrimeDensity1` is upward closed under `⊆`. -/
theorem hasPrimeDensity1_univ_and_mono :
    HasPrimeDensity1 Set.univ ∧
      ∀ {S₁ S₂ : Set ℕ}, HasPrimeDensity1 S₁ → S₁ ⊆ S₂ → HasPrimeDensity1 S₂ := by
  refine ⟨fun ε hε ↦ ⟨0, fun N _ ↦ ?_⟩, fun {S₁ S₂} h1 hsub ε hε ↦ ?_⟩
  · classical
    rw [show primeCountUpTo Set.univ N = primeCountAll N by simp [primeCountUpTo, primeCountAll]]
    have hnn : (0 : ℚ) ≤ (primeCountAll N : ℚ) := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨N₀, hN₀⟩ := h1 ε hε
    refine ⟨N₀, fun N hN ↦ (hN₀ N hN).trans ?_⟩
    classical
    exact_mod_cast Finset.card_le_card fun p hp ↦ by
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, hsub hp.2.2⟩
/-- Intersection of two prime-density-`1` sets has prime density `1`. -/
theorem HasPrimeDensity1.inter {S₁ S₂ : Set ℕ}
    (h₁ : HasPrimeDensity1 S₁) (h₂ : HasPrimeDensity1 S₂) : HasPrimeDensity1 (S₁ ∩ S₂) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hb1 := hN₁ N ((le_max_left _ _).trans hN)
  have hb2 := hN₂ N ((le_max_right _ _).trans hN)
  have hie : (primeCountUpTo S₁ N : ℚ) + (primeCountUpTo S₂ N : ℚ) ≤
      (primeCountUpTo (S₁ ∩ S₂) N : ℚ) + (primeCountAll N : ℚ) := by
    exact_mod_cast primeCountUpTo_inter_add_ge S₁ S₂ N
  linarith
/-- Removing any finite set `F : Finset ℕ` preserves `HasPrimeDensity1`. -/
theorem HasPrimeDensity1.sdiff_finset {S : Set ℕ} (hS : HasPrimeDensity1 S) (F : Finset ℕ) :
    HasPrimeDensity1 (S \ (F : Set ℕ)) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hS (ε / 2) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * (F.card : ℚ)) / ε)
  obtain ⟨N₂, hN₂⟩ := primeCountAll_mono_and_unbounded.2 k
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hb1 := hN₁ N ((le_max_left _ _).trans hN)
  have hpi_ge : (k : ℚ) ≤ (primeCountAll N : ℚ) := by
    exact_mod_cast hN₂.trans
      (primeCountAll_mono_and_unbounded.1 N₂ N ((le_max_right _ _).trans hN))
  have hF_small : (F.card : ℚ) ≤ (ε / 2) * (primeCountAll N : ℚ) := by
    have hk_mul : 2 * (F.card : ℚ) < (k : ℚ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith
  have hsdiff : primeCountUpTo S N ≤ primeCountUpTo (S \ (F : Set ℕ)) N + F.card := by
    classical
    let A := (Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∈ S)
    let B := (Finset.Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∈ S \ (F : Set ℕ))
    have hA : primeCountUpTo S N = A.card := congrArg Finset.card (Finset.ext fun x ↦ by simp [A])
    have hB : primeCountUpTo (S \ (F : Set ℕ)) N = B.card :=
      congrArg Finset.card (Finset.ext fun x ↦ by simp [B])
    have hsub : A ⊆ B ∪ F := fun x hx ↦ by
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Set.mem_sdiff, Finset.mem_coe] at hx ⊢
      exact if hxF : x ∈ F then Or.inr hxF else Or.inl ⟨hx.1, hx.2.1, hx.2.2, hxF⟩
    rw [hA, hB]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le B F)
  have hsdiffQ : (primeCountUpTo S N : ℚ) ≤
      (primeCountUpTo (S \ (F : Set ℕ)) N : ℚ) + (F.card : ℚ) := by exact_mod_cast hsdiff
  linarith
/-- Every set of primes with `HasPrimeDensity1` contains arbitrarily large primes `ℓ ≥ B`. -/
theorem HasPrimeDensity1.exists_prime_ge {S : Set ℕ} (hS : HasPrimeDensity1 S) (B : ℕ) :
    ∃ ℓ : ℕ, B ≤ ℓ ∧ ℓ.Prime ∧ ℓ ∈ S := by
  have hrem := hS.sdiff_finset (Finset.range B)
  obtain ⟨N₀, hN₀⟩ := hrem (1 / 2) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := primeCountAll_mono_and_unbounded.2 1
  set N := max N₀ N₁
  have hpi : (1 : ℚ) ≤ (primeCountAll N : ℚ) := by
    exact_mod_cast hN₁.trans (primeCountAll_mono_and_unbounded.1 N₁ N (le_max_right _ _))
  have hb := hN₀ N (le_max_left _ _)
  have hposQ : (0 : ℚ) < (primeCountUpTo (S \ (Finset.range B : Set ℕ)) N : ℚ) := by linarith
  have hpos : 0 < primeCountUpTo (S \ (Finset.range B : Set ℕ)) N := by exact_mod_cast hposQ
  classical
  unfold primeCountUpTo at hpos
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Set.mem_sdiff, Finset.mem_coe, Finset.mem_range, not_lt] at hℓ
  exact ⟨ℓ, hℓ.2.2.2, hℓ.2.1, hℓ.2.2.1⟩
/-- Unramified, crystalline, Fontaine–Laffaille, above-threshold locus `Σ_good(M)` of primes `ℓ`. -/
def goodCrysSet3 (M : LarsenMonodromySpec3) : Set ℕ :=
  {ℓ : ℕ | ℓ ∉ M.baseSpec.badPrimes ∧ M.crysCutoff ≤ ℓ ∧
    adequacyPrimeThreshold 3 < ℓ ∧
    IsFontaineLaffaille3 M.baseSpec.hodgeLow M.baseSpec.hodgeHigh ℓ}
/-- Larsen's hypersurface-maximality locus `Σ_LP(M) = {ℓ : maxIndicator ℓ ≠ 0}`. -/
def larsenMaxSet3 (M : LarsenMonodromySpec3) : Set ℕ := {ℓ : ℕ | M.maxIndicator ℓ ≠ 0}
/-- Residual diagonal torus matrix `diagMat3(a(ℓ), b(ℓ), c(ℓ))` in `M₃(𝔽_ℓ)`. -/
def resDiagMat3 (M : LarsenMonodromySpec3) (ℓ : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod ℓ) :=
  diagMat3 (M.resDiag1 ℓ : ZMod ℓ) (M.resDiag2 ℓ : ZMod ℓ) (M.resDiag3 ℓ : ZMod ℓ)
/-- Determinant of `resDiagMat3 M ℓ`. -/
theorem det_resDiagMat3 (M : LarsenMonodromySpec3) (ℓ : ℕ) :
    (resDiagMat3 M ℓ).det =
      (M.resDiag1 ℓ : ZMod ℓ) * (M.resDiag2 ℓ : ZMod ℓ) * (M.resDiag3 ℓ : ZMod ℓ) :=
  (det_and_trace_diagMat3 _ _ _).1
/-- For any `M` with regular polarized weights, `goodCrysSet3 M` has prime density `1`. -/
theorem hasPrimeDensity1_goodCrysSet3 {M : LarsenMonodromySpec3}
    (hReg : IsRegularWeight3 M.baseSpec.hodgeLow M.baseSpec.hodgeMid M.baseSpec.hodgeHigh) :
    HasPrimeDensity1 (goodCrysSet3 M) := by
  have h12 : M.baseSpec.hodgeLow < M.baseSpec.hodgeMid := hReg.1
  have h23 : M.baseSpec.hodgeMid < M.baseSpec.hodgeHigh := hReg.2.1
  obtain ⟨Kfl, hKfl⟩ := Int.eq_ofNat_of_zero_le
    (by omega : 0 ≤ M.baseSpec.hodgeHigh - M.baseSpec.hodgeLow + 2)
  set B := max M.crysCutoff (max 9 Kfl)
  let F : Finset ℕ := M.baseSpec.badPrimes ∪ Finset.range B
  refine hasPrimeDensity1_univ_and_mono.2 (hasPrimeDensity1_univ_and_mono.1.sdiff_finset F) ?_
  intro ℓ hℓ
  simp only [F, Set.mem_sdiff, Finset.coe_union, Set.mem_union, Finset.mem_coe,
    Finset.mem_range, not_or, not_lt] at hℓ
  refine ⟨hℓ.2.1, (le_max_left _ _).trans hℓ.2.2, ?_, ⟨by omega, ?_⟩⟩
  · have h9 : 9 ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ.2.2
    simp only [adequacyPrimeThreshold]
    omega
  · have hK : Kfl ≤ ℓ := ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ.2.2
    omega
/-- Simultaneous good crystalline, Larsen-maximal, unit-det, and irreducible prime predicate. -/
def IsGoodIrredLarsenPrime3 (M : LarsenMonodromySpec3) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ ∈ goodCrysSet3 M ∩ larsenMaxSet3 M ∧
    IsUnit (resDiagMat3 M ℓ).det ∧ IsIrredPair3 (resDiagMat3 M ℓ) (permCycle3 (ZMod ℓ))
/-- Unfolding characterization of `IsGoodIrredLarsenPrime3`. -/
@[scoped simp] theorem isGoodIrredLarsenPrime3_iff (M : LarsenMonodromySpec3) (ℓ : ℕ) :
    IsGoodIrredLarsenPrime3 M ℓ ↔ ℓ.Prime ∧ ℓ ∈ goodCrysSet3 M ∩ larsenMaxSet3 M ∧
      IsUnit (resDiagMat3 M ℓ).det ∧ IsIrredPair3 (resDiagMat3 M ℓ) (permCycle3 (ZMod ℓ)) := Iff.rfl
/-- Combined Larsen–BLGGT prime-switching theorem in dimension `3`. -/
theorem exists_good_adequate_prime_ge {M : LarsenMonodromySpec3}
    (hReg : IsRegularWeight3 M.baseSpec.hodgeLow M.baseSpec.hodgeMid M.baseSpec.hodgeHigh)
    (hLP : HasPrimeDensity1 (larsenMaxSet3 M))
    (hSep : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∈ larsenMaxSet3 M → adequacyPrimeThreshold 3 < ℓ →
      IsUnit ((M.resDiag1 ℓ : ZMod ℓ) * (M.resDiag2 ℓ : ZMod ℓ) * (M.resDiag3 ℓ : ZMod ℓ)) ∧
        (M.resDiag1 ℓ : ZMod ℓ) ≠ (M.resDiag2 ℓ : ZMod ℓ))
    (B : ℕ) :
    HasPrimeDensity1 (goodCrysSet3 M ∩ larsenMaxSet3 M) ∧
      ∃ ℓ : ℕ, max B 11 ≤ ℓ ∧ IsGoodIrredLarsenPrime3 M ℓ ∧
        IsAdequateSet3 ℓ (monomialToricSet3 ℓ) := by
  have hDens : HasPrimeDensity1 (goodCrysSet3 M ∩ larsenMaxSet3 M) :=
    (hasPrimeDensity1_goodCrysSet3 hReg).inter hLP
  obtain ⟨ℓ, hℓB, hℓP, hℓMem⟩ := hDens.exists_prime_ge (max B 11)
  have hFact : Fact ℓ.Prime := ⟨hℓP⟩
  have hgt8 : adequacyPrimeThreshold 3 < ℓ := hℓMem.1.2.2.1
  obtain ⟨hu, hne⟩ := hSep ℓ hℓP hℓMem.2 hgt8
  exact ⟨hDens, ℓ, hℓB, ⟨hℓP, hℓMem, (det_resDiagMat3 M ℓ).symm ▸ hu,
    isIrredPair3_diag_cycle hne⟩, isAdequateSet3_monomialToricSet3 hgt8⟩
end LarsenDensity
/-! ### 5. Closed Ground Instances and Hypothesis-Sharpness Counterexamples -/
section GroundAndSharpness
/-- Closed symmetric-square elliptic-curve specification with weights `(0, 1, 2)`. -/
def symSqEllipticSpec3 : CompatibleGalSpec3 :=
  { frobTrace1 := fun p ↦ 1 + (p : ℤ) + (p : ℤ) ^ 2
    frobTrace2 := fun p ↦ (p : ℤ) * (1 + (p : ℤ) + (p : ℤ) ^ 2)
    frobDet3 := fun p ↦ (p : ℤ) ^ 3, badPrimes := {11}
    hodgeLow := 0, hodgeMid := 1, hodgeHigh := 2, connCompIdx := 1, galRank := 3 }
/-- Closed regular weight-`(0, 2, 4)` compatible specification ramified only at `{2, 3}`. -/
def cmFreeWeightFourSpec3 : CompatibleGalSpec3 :=
  { frobTrace1 := fun p ↦ 1 + (p : ℤ) ^ 2 + (p : ℤ) ^ 4
    frobTrace2 := fun p ↦ (p : ℤ) ^ 2 * (1 + (p : ℤ) ^ 2 + (p : ℤ) ^ 4)
    frobDet3 := fun p ↦ (p : ℤ) ^ 6, badPrimes := {2, 3}
    hodgeLow := 0, hodgeMid := 2, hodgeHigh := 4, connCompIdx := 1, galRank := 3 }
/-- Closed non-connected (`connCompIdx = 3`) trihedral induced boundary specification. -/
def trihedralInducedSpec3 : CompatibleGalSpec3 :=
  { frobTrace1 := fun p ↦ if p % 3 = 1 then 3 * (p : ℤ) else 0
    frobTrace2 := fun p ↦ if p % 3 = 1 then 3 * (p : ℤ) ^ 2 else 0
    frobDet3 := fun p ↦ (p : ℤ) ^ 3, badPrimes := {3, 7}
    hodgeLow := 0, hodgeMid := 1, hodgeHigh := 2, connCompIdx := 3, galRank := 3 }
/-- Closed Larsen monodromy specification attached to `symSqEllipticSpec3`. -/
def symSqMonodromySpec3 : LarsenMonodromySpec3 :=
  { baseSpec := symSqEllipticSpec3, crysCutoff := 11, resDiag1 := fun _ ↦ 1
    resDiag2 := fun _ ↦ 2, resDiag3 := fun _ ↦ 4
    maxIndicator := fun ℓ ↦ if ℓ = 11 then 0 else 1 }
/-- Closed Larsen monodromy specification attached to `cmFreeWeightFourSpec3`. -/
def weightFourMonodromySpec3 : LarsenMonodromySpec3 :=
  { baseSpec := cmFreeWeightFourSpec3, crysCutoff := 13, resDiag1 := fun _ ↦ 1
    resDiag2 := fun _ ↦ 3, resDiag3 := fun _ ↦ 9, maxIndicator := fun _ ↦ 1 }
/-- Closed degenerate boundary monodromy specification attached to `trihedralInducedSpec3`. -/
def reducibleBoundarySpec3 : LarsenMonodromySpec3 :=
  { baseSpec := trihedralInducedSpec3, crysCutoff := 5, resDiag1 := fun _ ↦ 1
    resDiag2 := fun _ ↦ 1, resDiag3 := fun _ ↦ 1
    maxIndicator := fun ℓ ↦ if ℓ % 3 = 1 then 1 else 0 }
/-- Ground verification of Frobenius and ramification fields on `symSqEllipticSpec3`. -/
theorem symSqEllipticSpec3_frob_fields :
    CompatibleGalSpec3.frobTrace1 symSqEllipticSpec3 5 = 31 ∧
      CompatibleGalSpec3.frobTrace2 symSqEllipticSpec3 5 = 155 ∧
      CompatibleGalSpec3.frobDet3 symSqEllipticSpec3 5 = 125 ∧
      CompatibleGalSpec3.badPrimes symSqEllipticSpec3 = {11} :=
  ⟨by decide, by decide, by decide, rfl⟩
/-- Ground verification of weight, connectedness, and rank fields on ground specifications. -/
theorem compatibleGalSpec3_weight_and_conn_fields :
    IsRegularWeight3 (CompatibleGalSpec3.hodgeLow symSqEllipticSpec3)
        (CompatibleGalSpec3.hodgeMid symSqEllipticSpec3)
        (CompatibleGalSpec3.hodgeHigh symSqEllipticSpec3) ∧
      CompatibleGalSpec3.connCompIdx symSqEllipticSpec3 = 1 ∧
      CompatibleGalSpec3.galRank symSqEllipticSpec3 = 3 ∧
      IsRegularWeight3 (CompatibleGalSpec3.hodgeLow cmFreeWeightFourSpec3)
        (CompatibleGalSpec3.hodgeMid cmFreeWeightFourSpec3)
        (CompatibleGalSpec3.hodgeHigh cmFreeWeightFourSpec3) :=
  ⟨⟨by decide, by decide, by decide⟩, rfl, rfl, ⟨by decide, by decide, by decide⟩⟩
/-- Ground verification of Fontaine–Laffaille bounds and inert Frobenius polynomial. -/
theorem ground_fl_and_trihedral_fields :
    IsFontaineLaffaille3 (CompatibleGalSpec3.hodgeLow symSqEllipticSpec3)
        (CompatibleGalSpec3.hodgeHigh symSqEllipticSpec3) 11 ∧
      IsFontaineLaffaille3 (CompatibleGalSpec3.hodgeLow cmFreeWeightFourSpec3)
        (CompatibleGalSpec3.hodgeHigh cmFreeWeightFourSpec3) 11 ∧
      CompatibleGalSpec3.connCompIdx trihedralInducedSpec3 = 3 ∧
      specFrobPoly3 ℤ trihedralInducedSpec3 5 = 1 - C (125 : ℤ) * X ^ 3 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, rfl, ?_⟩
  unfold specFrobPoly3 trihedralInducedSpec3
  have h5 : ¬ (5 % 3 = 1) := by decide
  simp only [h5, ↓reduceIte]
  norm_num
/-- Ground verification of all six fields of `LarsenMonodromySpec3` across closed instances. -/
theorem larsenMonodromySpec3_all_fields :
    LarsenMonodromySpec3.baseSpec symSqMonodromySpec3 = symSqEllipticSpec3 ∧
      LarsenMonodromySpec3.crysCutoff symSqMonodromySpec3 = 11 ∧
      LarsenMonodromySpec3.maxIndicator symSqMonodromySpec3 13 = 1 ∧
      (LarsenMonodromySpec3.resDiag1 symSqMonodromySpec3 13 +
        LarsenMonodromySpec3.resDiag2 weightFourMonodromySpec3 13 +
        LarsenMonodromySpec3.resDiag3 reducibleBoundarySpec3 13 = 5) :=
  ⟨rfl, rfl, by decide, rfl⟩
/-- Unconditional ground prime-switching density theorem for `symSqMonodromySpec3` and
`weightFourMonodromySpec3`. -/
theorem hasPrimeDensity1_ground_monodromy :
    HasPrimeDensity1 (goodCrysSet3 symSqMonodromySpec3 ∩ larsenMaxSet3 symSqMonodromySpec3) ∧
      HasPrimeDensity1
        (goodCrysSet3 weightFourMonodromySpec3 ∩ larsenMaxSet3 weightFourMonodromySpec3) := by
  have hReg1 : IsRegularWeight3 0 1 2 := ⟨by decide, by decide, by decide⟩
  have hReg2 : IsRegularWeight3 0 2 4 := ⟨by decide, by decide, by decide⟩
  constructor
  · refine (hasPrimeDensity1_goodCrysSet3 hReg1).inter
      (hasPrimeDensity1_univ_and_mono.2 (hasPrimeDensity1_univ_and_mono.1.sdiff_finset {11}) ?_)
    intro ℓ hℓ
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_singleton] at hℓ
    simp [larsenMaxSet3, symSqMonodromySpec3, hℓ.2]
  · refine (hasPrimeDensity1_goodCrysSet3 hReg2).inter ?_
    have heq : larsenMaxSet3 weightFourMonodromySpec3 = Set.univ :=
      Set.ext fun ℓ ↦ by simp [larsenMaxSet3, weightFourMonodromySpec3]
    rw [heq]
    exact hasPrimeDensity1_univ_and_mono.1
/-- Reducible `2 ⊕ 1` parabolic matrix submodule `P_{1,2}(R) = {M ∈ M₃(R) : M₁₀ = 0 ∧ M₂₀ = 0}`. -/
def parabolicLineSubmod (R : Type*) [CommRing R] : Submodule R (Matrix (Fin 3) (Fin 3) R) :=
  ⟨⟨⟨{M | M 1 0 = 0 ∧ M 2 0 = 0}, fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩⟩,
    ⟨rfl, rfl⟩⟩, fun _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩⟩
@[scoped simp] theorem mem_parabolicLineSubmod_iff {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} : M ∈ parabolicLineSubmod R ↔ M 1 0 = 0 ∧ M 2 0 = 0 := Iff.rfl
/-- Explicit `R`-linear isomorphism `parabolicLineSubmod R ≃ₗ[R] (Fin 7 → R)`. -/
def parabolicLineEquivFin7 (R : Type*) [CommRing R] :
    parabolicLineSubmod R ≃ₗ[R] (Fin 7 → R) where
  toFun M
    | 0 => M.1 0 0 | 1 => M.1 0 1 | 2 => M.1 0 2 | 3 => M.1 1 1
    | 4 => M.1 1 2 | 5 => M.1 2 1 | 6 => M.1 2 2
  map_add' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  map_smul' _ _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  invFun v := ⟨Matrix.of fun
    | 0, 0 => v 0 | 0, 1 => v 1 | 0, 2 => v 2 | 1, 0 => 0 | 1, 1 => v 3
    | 1, 2 => v 4 | 2, 0 => 0 | 2, 1 => v 5 | 2, 2 => v 6, ⟨rfl, rfl⟩⟩
  left_inv M := Subtype.ext <| Matrix.ext fun
    | 1, 0 => M.2.1.symm | 2, 0 => M.2.2.symm
    | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => rfl
  right_inv _ := funext fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
/-- Every pair in `parabolicLineSubmod K` stabilizes `K · e₀` and shares `e₀` as an eigenvector. -/
theorem isInvSubmod3_and_commonEigvec_parabolic {K : Type*} [Field K]
    {A B : Matrix (Fin 3) (Fin 3) K}
    (hA : A ∈ parabolicLineSubmod K) (hB : B ∈ parabolicLineSubmod K) (v : Fin 7 → K) :
    IsInvSubmod3 A (Submodule.span K {Pi.single 0 (1 : K)}) ∧
      HasCommonEigvec3 A B ∧ ((parabolicLineEquivFin7 K).symm v).1 1 0 = 0 := by
  let e0 : Fin 3 → K := Pi.single 0 1
  have he0_ne : e0 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [e0] using congrFun h0 0)
  have heig : ∀ M : Matrix (Fin 3) (Fin 3) K, M ∈ parabolicLineSubmod K →
      M *ᵥ e0 = M 0 0 • e0 := fun M hM ↦ vec3_ext
    (by simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    (by simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM.1])
    (by simp [e0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM.2])
  refine ⟨fun w hw ↦ ?_, ⟨e0, he0_ne, ⟨A 0 0, heig A hA⟩, ⟨B 0 0, heig B hB⟩⟩, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [Matrix.mulVec_smul, heig A hA]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton.mpr ⟨A 0 0, rfl⟩)
/-- **Sharpness Theorem (a)**: `parabolicLineSubmod K` has dimension `7` and fails adequacy. -/
theorem not_isAdequateSet3_of_parabolic (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    finrank K (parabolicLineSubmod K) = 7 ∧
      (∀ A B : Matrix (Fin 3) (Fin 3) K,
        A ∈ parabolicLineSubmod K → B ∈ parabolicLineSubmod K → ¬ IsIrredPair3 A B) ∧
      (∀ H : Set (Matrix (Fin 3) (Fin 3) (ZMod p)),
        H ⊆ (parabolicLineSubmod (ZMod p) : Set _) →
          Submodule.span (ZMod p) H ≠ ⊤ ∧ ¬ IsAdequateSet3 p H) := by
  refine ⟨(parabolicLineEquivFin7 K).finrank_eq.trans (Module.finrank_fin_fun K), ?_, ?_⟩
  · intro A B hA hB hirr
    let e0 : Fin 3 → K := Pi.single 0 1
    let W : Submodule K (Fin 3 → K) := Submodule.span K {e0}
    have he0_ne : e0 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [e0] using congrFun h0 0)
    rcases hirr W (isInvSubmod3_and_commonEigvec_parabolic hA hB 0).1
      (isInvSubmod3_and_commonEigvec_parabolic hB hA 0).1 with hbot | htop
    · have he0 : e0 ∈ W := Submodule.mem_span_singleton_self e0
      rw [hbot, Submodule.mem_bot] at he0
      exact he0_ne he0
    · have hfW : finrank K W = 1 := finrank_span_singleton he0_ne
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfW
      omega
  · intro H hH
    have hspan_le : Submodule.span (ZMod p) H ≤ parabolicLineSubmod (ZMod p) :=
      Submodule.span_le.mpr hH
    have hnot_top : Submodule.span (ZMod p) H ≠ ⊤ := fun htop ↦ by
      have hP_in := hspan_le (htop.symm ▸ Submodule.mem_top : permCycle3 (ZMod p) ∈ _)
      have h20 : permCycle3 (ZMod p) 2 0 = 1 := by simp [permCycle3]
      exact one_ne_zero (h20.symm.trans hP_in.2)
    refine ⟨hnot_top, fun hAd ↦ hnot_top ?_⟩
    rw [eq_top_iff, ← hAd.2.2.2]
    exact Submodule.span_mono fun g hg ↦ hg.1
/-- Imprimitive pure `3`-cycle set `{1, c • P, c² • P²}` modeling inert/cyclic reductions. -/
def imprimitiveCycleSet3 (R : Type*) [CommRing R] (c : R) : Set (Matrix (Fin 3) (Fin 3) R) :=
  {1, c • permCycle3 R, c ^ 2 • permCycle3 R ^ 2}
/-- **Sharpness Theorem (b)**: `reducibleBoundarySpec3` and `imprimitiveCycleSet3` fail adequacy. -/
theorem not_isAdequateSet3_imprimitive (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod p)) ∈ imprimitiveCycleSet3 (ZMod p) c ∧
      ¬ IsIrredPair3 (resDiagMat3 reducibleBoundarySpec3 p) (permCycle3 (ZMod p)) ∧
      finrank (ZMod p) (Submodule.span (ZMod p) (imprimitiveCycleSet3 (ZMod p) c)) ≤ 3 ∧
      ¬ IsAdequateSet3 p (imprimitiveCycleSet3 (ZMod p) c) := by
  have hnot_irr : ¬ IsIrredPair3 (resDiagMat3 reducibleBoundarySpec3 p) (permCycle3 (ZMod p)) :=
    fun hirr ↦ by
      let ones : Fin 3 → ZMod p := fun _ ↦ 1
      let W : Submodule (ZMod p) (Fin 3 → ZMod p) := Submodule.span (ZMod p) {ones}
      have hD_inv : IsInvSubmod3 (resDiagMat3 reducibleBoundarySpec3 p) W := fun v hv ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [show resDiagMat3 reducibleBoundarySpec3 p = 1 by
          simp [resDiagMat3, reducibleBoundarySpec3], Matrix.one_mulVec]
        exact Submodule.smul_mem W r (Submodule.mem_span_singleton_self ones)
      have hP_inv : IsInvSubmod3 (permCycle3 (ZMod p)) W := fun v hv ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [show permCycle3 (ZMod p) *ᵥ (r • ones) = r • ones from vec3_ext
          (by simp [permCycle3, Matrix.mulVec, dotProduct, ones])
          (by simp [permCycle3, Matrix.mulVec, dotProduct, ones])
          (by simp [permCycle3, Matrix.mulVec, dotProduct, ones])]
        exact Submodule.smul_mem W r (Submodule.mem_span_singleton_self ones)
      rcases hirr W hD_inv hP_inv with hbot | htop
      · have hmem : ones ∈ W := Submodule.mem_span_singleton_self ones
        rw [hbot, Submodule.mem_bot] at hmem
        exact one_ne_zero (congrFun hmem 0)
      · have hfW : finrank (ZMod p) W = 1 := finrank_span_singleton
          (fun h0 ↦ one_ne_zero (congrFun h0 0))
        rw [htop, finrank_top, Module.finrank_fin_fun] at hfW
        omega
  have hfin3 : finrank (ZMod p)
      (Submodule.span (ZMod p) (imprimitiveCycleSet3 (ZMod p) c)) ≤ 3 := by
    classical
    let F : Finset (Matrix (Fin 3) (Fin 3) (ZMod p)) :=
      {1, c • permCycle3 (ZMod p), c ^ 2 • permCycle3 (ZMod p) ^ 2}
    have hcoe : (F : Set (Matrix (Fin 3) (Fin 3) (ZMod p))) = imprimitiveCycleSet3 (ZMod p) c := by
      simp [F, imprimitiveCycleSet3]
    rw [← hcoe]
    exact (finrank_span_finset_le_card F).trans (by
      refine (Finset.card_insert_le _ _).trans ?_
      have h2 : ({c • permCycle3 (ZMod p), c ^ 2 • permCycle3 (ZMod p) ^ 2} :
          Finset (Matrix (Fin 3) (Fin 3) (ZMod p))).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega)
  refine ⟨by simp [imprimitiveCycleSet3], hnot_irr, hfin3, fun hAd ↦ ?_⟩
  have hle : Submodule.span (ZMod p)
      {g | g ∈ imprimitiveCycleSet3 (ZMod p) c ∧ IsCoprimeSemisimple3 p g} ≤
      Submodule.span (ZMod p) (imprimitiveCycleSet3 (ZMod p) c) :=
    Submodule.span_mono fun g hg ↦ hg.1
  rw [hAd.2.2.2] at hle
  rw [top_unique hle, finrank_top, (mat3EquivFin9 (ZMod p)).finrank_eq,
    Module.finrank_fin_fun (ZMod p)] at hfin3
  omega
/-- Scalar collapse `I₃ ∈ 𝔰𝔩₃(𝔽₃)` and failure of direct-sum splitting in characteristic `3`. -/
theorem one_mem_tracelessSubmod3_mod_three :
    3 ≤ adequacyPrimeThreshold 3 ∧
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ tracelessSubmod3 (ZMod 3) ∧
      Submodule.span (ZMod 3) {(1 : Matrix (Fin 3) (Fin 3) (ZMod 3))} ⊔
        tracelessSubmod3 (ZMod 3) = tracelessSubmod3 (ZMod 3) := by
  have h1_mem : (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ tracelessSubmod3 (ZMod 3) := by
    rw [mem_tracelessSubmod3_iff, Matrix.trace_one, Fintype.card_fin]
    rfl
  exact ⟨by decide, h1_mem, sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h1_mem)⟩
/-- **Sharpness Theorem (c)**: over `𝔽₃`, every subset `H ⊆ M₃(𝔽₃)` fails adequacy. -/
theorem not_isAdequateSet3_mod_three (H : Set (Matrix (Fin 3) (Fin 3) (ZMod 3))) :
    (∃ X ∈ tracelessSubmod3 (ZMod 3), X ≠ 0 ∧ ∀ g ∈ H, g * X = X * g) ∧
      ¬ IsAdequateSet3 3 H := by
  have h1_mem := one_mem_tracelessSubmod3_mod_three.2.1
  refine ⟨⟨1, h1_mem, fun h0 ↦ one_ne_zero (congrFun (congrFun h0 0) 0), fun _ _ ↦ by simp⟩, ?_⟩
  intro hAd
  exact one_ne_zero (congrFun (congrFun (hAd.2.2.1 1 h1_mem (fun _ _ ↦ by simp)) 0) 0)
end GroundAndSharpness
end NumberTheory.GaloisDeformation.LarsenPinkIrred3
