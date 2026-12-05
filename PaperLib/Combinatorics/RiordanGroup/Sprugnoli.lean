module

public import PaperLib.Combinatorics.RiordanGroup.Aerated
public import PaperLib.RingTheory.PowerSeries.Sqrt

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The Sprugnoli Group, Horizontal Aerations, and Fundamental Theorem of Sprugnoli Arrays

Barry's Sprugnoli arrays and the Sprugnoli group over any commutative ring `R`:
1. **Sprugnoli triples, arrays, and horizontal aerations**: `PowerSeries.SprugnoliGroup R`
   (`\mathcal{S}(R) = \mathcal{F}_0(R) × \mathcal{F}_1(R) × \mathcal{F}_1^{\mathrm{odd}}(R)`),
   `PowerSeries.sprugnoliArray`, `PowerSeries.sprugnoliTrunc`, `PowerSeries.horizAerateEven`, and
   `PowerSeries.horizAerateOdd`.
2. **Stretched Riordan decomposition, lower-triangularity, and generating series**: aerated
   stretched Riordan decomposition, lower-triangularity (`PowerSeries.sprugnoliLowerTriangular`),
   unit diagonal formulas, and rational bivariate and row-sum generating function identities.
3. **Fundamental Theorem of Sprugnoli Arrays**: `PowerSeries.sprugnoliAct`, finite coefficient-sum
   identity `PowerSeries.sum_sprugnoliArray_mul_coeff`, `R`-linearity, and `expand 2` multipliers.
4. **The Sprugnoli group, explicit inverse, odd square-root bridge, and Appell embedding**: group
   structure on `PowerSeries.SprugnoliGroup R`, faithful matrix representations into
   `Matrix.LowerTriangularInf R` and `Matrix.GeneralLinearGroup (Fin N) R`, distributive action on
   `R⟦X⟧`, Barry's odd-square-root inverse bridge via `PowerSeries.posSqrt`, and the faithful
   Appell embedding `PowerSeries.SprugnoliGroup.unitsToSprugnoliHom` and `RiordanArray` bridges.

## Main declarations

* `PowerSeries.SprugnoliGroup`, `PowerSeries.sprugnoliArray`, `PowerSeries.sprugnoliTrunc`,
  `PowerSeries.horizAerateEven`, `PowerSeries.horizAerateOdd`, `PowerSeries.horizAerateEvenTrunc`,
  `PowerSeries.horizAerateOddTrunc`, `PowerSeries.sprugnoliLowerTriangular`.
* `PowerSeries.sprugnoliArray_eq_horizAerateEven_add_horizAerateOdd`,
  `PowerSeries.bivGenFun_sprugnoliArray`, `PowerSeries.rowSumSeries_sprugnoliArray`,
  `PowerSeries.sprugnoliAct`, `PowerSeries.sum_sprugnoliArray_mul_coeff`,
  `PowerSeries.sprugnoliActLinearMap`, `PowerSeries.sprugnoliAct_mul_expand_two`.
* `PowerSeries.SprugnoliGroup.toLowerTriangularHom`, `PowerSeries.SprugnoliGroup.truncGLHom`,
  `PowerSeries.SprugnoliGroup.invCore`, `PowerSeries.SprugnoliGroup.inv_eq_invCore_mul_appell`,
  `PowerSeries.exists_oddOrderOneSet_sq_eq_X_mul`,
  `PowerSeries.expand_two_substInv_evenBisect_eq_sq`,
  `PowerSeries.SprugnoliGroup.inv_eq_of_sq_eq_X_mul_f₂`,
  `PowerSeries.SprugnoliGroup.appell`, `PowerSeries.SprugnoliGroup.unitsToSprugnoliHom`,
  `PowerSeries.SprugnoliGroup.appell_toLowerTriangular_eq_riordanArray`,
  `PowerSeries.SprugnoliGroup.one_toLowerTriangular_eq_aeratedAppell`,
  `PowerSeries.SprugnoliGroup.appell_expand_two_toLowerTriangular_eq`.
-/

public section
noncomputable section

namespace PowerSeries

open PaperLib.PowerSeries

/-! ### 1. Sprugnoli Triples, Arrays, Truncations, and Horizontal Aerations -/

/-- Bundled carrier `\mathcal{S}(R) = \mathcal{F}_0(R) × \mathcal{F}_1(R) ×
\mathcal{F}_1^{\mathrm{odd}}(R)` of Sprugnoli triples `(g, f₁, f₂)` over a commutative ring `R`. -/
@[ext] structure SprugnoliGroup (R : Type*) [CommRing R] where
  /-- Zeroth-column multiplier series `g ∈ orderSet R 0`. -/
  g : R⟦X⟧
  /-- Odd-column step factor `f₁ ∈ orderSet R 1`. -/
  f₁ : R⟦X⟧
  /-- Stretched odd step factor `f₂ ∈ oddOrderOneSet R`. -/
  f₂ : R⟦X⟧
  /-- Membership `g ∈ orderSet R 0` (`constantCoeff g ∈ Rˣ`). -/
  mem_orderSet_zero_g : g ∈ orderSet R 0
  /-- Membership `f₁ ∈ orderSet R 1` (`constantCoeff f₁ = 0` and `coeff 1 f₁ ∈ Rˣ`). -/
  mem_orderSet_one_f₁ : f₁ ∈ orderSet R 1
  /-- Membership `f₂ ∈ oddOrderOneSet R` (`f₂ ∈ orderSet R 1` and `f₂.IsOdd`). -/
  mem_oddOrderOneSet_f₂ : f₂ ∈ oddOrderOneSet R

namespace SprugnoliGroup
variable {R : Type*} [CommRing R]

/-- The constant coefficient of `A.g` is a unit in `R`. -/
theorem isUnit_constantCoeff_g (A : SprugnoliGroup R) : IsUnit (constantCoeff A.g) :=
  mem_orderSet_zero_iff.mp A.mem_orderSet_zero_g

/-- The multiplier series `A.g` is a multiplicative unit in `R⟦X⟧`. -/
theorem isUnit_g (A : SprugnoliGroup R) : IsUnit A.g :=
  mem_orderSet_zero_iff_isUnit.mp A.mem_orderSet_zero_g

@[simp] theorem constantCoeff_f₁ (A : SprugnoliGroup R) : constantCoeff A.f₁ = 0 :=
  (mem_orderSet_one_iff.mp A.mem_orderSet_one_f₁).1

/-- Invertibility of the linear coefficient `[x^1]A.f₁(x) ∈ Rˣ`. -/
theorem isUnit_coeff_one_f₁ (A : SprugnoliGroup R) : IsUnit (coeff 1 A.f₁) :=
  (mem_orderSet_one_iff.mp A.mem_orderSet_one_f₁).2

/-- Forgetful membership `A.f₂ ∈ orderSet R 1`. -/
theorem mem_orderSet_one_f₂ (A : SprugnoliGroup R) : A.f₂ ∈ orderSet R 1 :=
  (mem_oddOrderOneSet_iff.mp A.mem_oddOrderOneSet_f₂).1

@[simp] theorem constantCoeff_f₂ (A : SprugnoliGroup R) : constantCoeff A.f₂ = 0 :=
  (mem_orderSet_one_iff.mp A.mem_orderSet_one_f₂).1

/-- Invertibility of the linear coefficient `[x^1]A.f₂(x) ∈ Rˣ`. -/
theorem isUnit_coeff_one_f₂ (A : SprugnoliGroup R) : IsUnit (coeff 1 A.f₂) :=
  (mem_orderSet_one_iff.mp A.mem_orderSet_one_f₂).2

/-- Odd parity of `A.f₂`. -/
theorem isOdd_f₂ (A : SprugnoliGroup R) : A.f₂.IsOdd :=
  (mem_oddOrderOneSet_iff.mp A.mem_oddOrderOneSet_f₂).2

end SprugnoliGroup

section AerationsAndArrays
section ZeroAeration
variable {R : Type*} [Zero R]

/-- Even-column horizontal aeration `\mathcal{H}_{\mathrm{e}}(A)` of an `ℕ × ℕ` array `A`. -/
def horizAerateEven (A : ℕ → ℕ → R) (n k : ℕ) : R := if k % 2 = 0 then A n (k / 2) else 0

/-- Definitional expansion of `PowerSeries.horizAerateEven`. -/
theorem horizAerateEven_def (A : ℕ → ℕ → R) :
    horizAerateEven A = fun n k ↦ if k % 2 = 0 then A n (k / 2) else 0 := by rfl

theorem horizAerateEven_apply (A : ℕ → ℕ → R) (n k : ℕ) :
    horizAerateEven A n k = if k % 2 = 0 then A n (k / 2) else 0 := by rfl

@[simp, grind =] theorem horizAerateEven_two_mul (A : ℕ → ℕ → R) (n m : ℕ) :
    horizAerateEven A n (2 * m) = A n m := by
  rw [horizAerateEven_apply, Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_right _ two_pos]

@[simp, grind =] theorem horizAerateEven_two_mul_add_one (A : ℕ → ℕ → R) (n m : ℕ) :
    horizAerateEven A n (2 * m + 1) = 0 := by
  rw [horizAerateEven_apply, show (2 * m + 1) % 2 = 1 by omega, ite_eq_right one_ne_zero]

/-- Odd-column horizontal aeration `\mathcal{H}_{\mathrm{o}}(A)` of an `ℕ × ℕ` array `A`. -/
def horizAerateOdd (A : ℕ → ℕ → R) (n k : ℕ) : R := if k % 2 = 1 then A n (k / 2) else 0

/-- Definitional expansion of `PowerSeries.horizAerateOdd`. -/
theorem horizAerateOdd_def (A : ℕ → ℕ → R) :
    horizAerateOdd A = fun n k ↦ if k % 2 = 1 then A n (k / 2) else 0 := by rfl

theorem horizAerateOdd_apply (A : ℕ → ℕ → R) (n k : ℕ) :
    horizAerateOdd A n k = if k % 2 = 1 then A n (k / 2) else 0 := by rfl

@[simp, grind =] theorem horizAerateOdd_two_mul (A : ℕ → ℕ → R) (n m : ℕ) :
    horizAerateOdd A n (2 * m) = 0 := by
  rw [horizAerateOdd_apply, Nat.mul_mod_right, ite_eq_right zero_ne_one]

@[simp, grind =] theorem horizAerateOdd_two_mul_add_one (A : ℕ → ℕ → R) (n m : ℕ) :
    horizAerateOdd A n (2 * m + 1) = A n m := by
  rw [horizAerateOdd_apply, show (2 * m + 1) % 2 = 1 by omega, ite_eq_left rfl,
    show (2 * m + 1) / 2 = m by omega]

/-- Principal `N × N` matrix truncation of `PowerSeries.horizAerateEven A`. -/
def horizAerateEvenTrunc (N : ℕ) (A : ℕ → ℕ → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ horizAerateEven A i.1 j.1

@[simp] theorem horizAerateEvenTrunc_apply (N : ℕ) (A : ℕ → ℕ → R) (i j : Fin N) :
    horizAerateEvenTrunc N A i j = horizAerateEven A i.1 j.1 := by rfl

/-- Principal `N × N` matrix truncation of `PowerSeries.horizAerateOdd A`. -/
def horizAerateOddTrunc (N : ℕ) (A : ℕ → ℕ → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ horizAerateOdd A i.1 j.1

@[simp] theorem horizAerateOddTrunc_apply (N : ℕ) (A : ℕ → ℕ → R) (i j : Fin N) :
    horizAerateOddTrunc N A i j = horizAerateOdd A i.1 j.1 := by rfl

end ZeroAeration

section SemiringArray
variable {R : Type*} [Semiring R]

/-- The Sprugnoli array `S(g, f₁, f₂)` with `(n, k)`-entry
`[x^n](g(x) f₁(x)^{k % 2} (x f₂(x))^{k / 2})`. -/
def sprugnoliArray (g f₁ f₂ : R⟦X⟧) (n k : ℕ) : R :=
  coeff n (g * f₁ ^ (k % 2) * (X * f₂) ^ (k / 2))

/-- Definitional expansion of `PowerSeries.sprugnoliArray`. -/
theorem sprugnoliArray_def (g f₁ f₂ : R⟦X⟧) :
    sprugnoliArray g f₁ f₂ = fun n k ↦ coeff n (g * f₁ ^ (k % 2) * (X * f₂) ^ (k / 2)) := by rfl

@[simp, grind =] theorem sprugnoliArray_apply (g f₁ f₂ : R⟦X⟧) (n k : ℕ) :
    sprugnoliArray g f₁ f₂ n k = coeff n (g * f₁ ^ (k % 2) * (X * f₂) ^ (k / 2)) := by rfl

/-- Principal `N × N` matrix truncation `S_N(g, f₁, f₂)` of a Sprugnoli array. -/
def sprugnoliTrunc (N : ℕ) (g f₁ f₂ : R⟦X⟧) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ sprugnoliArray g f₁ f₂ i.1 j.1

theorem sprugnoliTrunc_def (N : ℕ) (g f₁ f₂ : R⟦X⟧) :
    sprugnoliTrunc N g f₁ f₂ = Matrix.of fun i j ↦ sprugnoliArray g f₁ f₂ i.1 j.1 := by rfl

@[simp, grind =] theorem sprugnoliTrunc_apply (N : ℕ) (g f₁ f₂ : R⟦X⟧) (i j : Fin N) :
    sprugnoliTrunc N g f₁ f₂ i j = coeff i.1 (g * f₁ ^ (j.1 % 2) * (X * f₂) ^ (j.1 / 2)) := by
  rfl

/-- Even-column formula `t_{n, 2m} = [x^n](g(x) (x f₂(x))^m)`. -/
theorem sprugnoliArray_two_mul (g f₁ f₂ : R⟦X⟧) (n m : ℕ) :
    sprugnoliArray g f₁ f₂ n (2 * m) = coeff n (g * (X * f₂) ^ m) := by
  rw [sprugnoliArray_apply, Nat.mul_mod_right, pow_zero, mul_one, Nat.mul_div_right _ two_pos]

/-- Odd-column formula `t_{n, 2m+1} = [x^n](g(x) f₁(x) (x f₂(x))^m)`. -/
theorem sprugnoliArray_two_mul_add_one (g f₁ f₂ : R⟦X⟧) (n m : ℕ) :
    sprugnoliArray g f₁ f₂ n (2 * m + 1) = coeff n (g * f₁ * (X * f₂) ^ m) := by
  rw [sprugnoliArray_apply, show (2 * m + 1) % 2 = 1 by omega, pow_one,
    show (2 * m + 1) / 2 = m by omega]

private lemma sprugnoliArray_one_X_X (n k : ℕ) :
    sprugnoliArray (1 : R⟦X⟧) X X n k = if n = k then 1 else 0 := by
  rw [sprugnoliArray_apply, one_mul, ← sq X, ← pow_mul, ← pow_add,
    show k % 2 + 2 * (k / 2) = k by omega, coeff_X_pow]

/-- Principal `N × N` truncation of `(1, X, X)` is the identity matrix. -/
@[simp] theorem sprugnoliTrunc_one_X_X (N : ℕ) : sprugnoliTrunc N (1 : R⟦X⟧) X X = 1 := by
  ext i j; rw [sprugnoliTrunc_apply, ← sprugnoliArray_apply, sprugnoliArray_one_X_X]
  simp only [Matrix.one_apply, Fin.ext_iff]

end SemiringArray
end AerationsAndArrays

/-! ### 2. Stretched Decomposition, Lower-Triangularity, and Generating Functions -/

section ArrayProperties
variable {R : Type*} [CommRing R]

/-- Decomposition `S(g, f₁, f₂) = \mathcal{H}_{\mathrm{e}}(T(g, X * f₂)) +
\mathcal{H}_{\mathrm{o}}(T(g * f₁, X * f₂))`. -/
theorem sprugnoliArray_eq_horizAerateEven_add_horizAerateOdd (g f₁ f₂ : R⟦X⟧) :
    sprugnoliArray g f₁ f₂ = horizAerateEven (riordanCoeff g (X * f₂)) +
      horizAerateOdd (riordanCoeff (g * f₁) (X * f₂)) := by
  ext n k; rw [Pi.add_apply, Pi.add_apply, horizAerateEven_apply, horizAerateOdd_apply]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
    simp [hk, sprugnoliArray_apply, riordanCoeff_eq]

namespace SprugnoliGroup
/-- For `A : SprugnoliGroup R`, `(A.g, X * A.f₂)` is a stretched Riordan pair. -/
theorem isStretchedRiordanPair_even (A : SprugnoliGroup R) :
    IsStretchedRiordanPair A.g (X * A.f₂) :=
  isStretchedRiordanPair_iff.mpr
    ⟨A.mem_orderSet_zero_g, X_mul_mem_orderSet_succ A.mem_orderSet_one_f₂⟩

/-- For `A : SprugnoliGroup R`, `(A.g * shiftX A.f₁, X * A.f₂)` is a stretched Riordan pair. -/
theorem isStretchedRiordanPair_odd_shift (A : SprugnoliGroup R) :
    IsStretchedRiordanPair (A.g * shiftX A.f₁) (X * A.f₂) :=
  isStretchedRiordanPair_iff.mpr
    ⟨mul_mem_orderSet A.mem_orderSet_zero_g
      (mem_orderSet_zero_iff.mpr (by rw [constantCoeff_shiftX]; exact A.isUnit_coeff_one_f₁)),
     X_mul_mem_orderSet_succ A.mem_orderSet_one_f₂⟩

/-- Initial zero row of `T(A.g * A.f₁, X * A.f₂)` for `A : SprugnoliGroup R`. -/
theorem riordanCoeff_mul_f₁_zero (A : SprugnoliGroup R) (m : ℕ) :
    riordanCoeff (A.g * A.f₁) (X * A.f₂) 0 m = 0 := by
  rw [riordanCoeff_eq, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, A.constantCoeff_f₁,
    mul_zero, zero_mul]

/-- Row-shifted relation `T(A.g * A.f₁, X * A.f₂)_{n+1, m} =
T(A.g * shiftX A.f₁, X * A.f₂)_{n, m}` for `A : SprugnoliGroup R`. -/
theorem riordanCoeff_mul_f₁_succ (A : SprugnoliGroup R) (n m : ℕ) :
    riordanCoeff (A.g * A.f₁) (X * A.f₂) (n + 1) m =
      riordanCoeff (A.g * shiftX A.f₁) (X * A.f₂) n m := by
  rw [riordanCoeff_eq, riordanCoeff_eq]
  conv_lhs => rw [← X_mul_shiftX_of_constantCoeff_eq_zero A.constantCoeff_f₁]
  rw [show A.g * (X * shiftX A.f₁) * (X * A.f₂) ^ m =
      X * (A.g * shiftX A.f₁ * (X * A.f₂) ^ m) by ring, coeff_succ_X_mul]
end SprugnoliGroup

private lemma sprugnoli_col_eq_X_pow_mul (g : R⟦X⟧) {f₁ f₂ : R⟦X⟧}
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) (k : ℕ) :
    g * f₁ ^ (k % 2) * (X * f₂) ^ (k / 2) =
      X ^ k * (g * shiftX f₁ ^ (k % 2) * shiftX f₂ ^ (k / 2)) := by
  conv_lhs => rw [← X_mul_shiftX_of_constantCoeff_eq_zero hf₁,
    ← X_mul_shiftX_of_constantCoeff_eq_zero hf₂]
  rw [mul_pow, ← mul_assoc X X, ← sq X, mul_pow, ← pow_mul,
    show g * (X ^ (k % 2) * shiftX f₁ ^ (k % 2)) * (X ^ (2 * (k / 2)) * shiftX f₂ ^ (k / 2)) =
      (X ^ (k % 2) * X ^ (2 * (k / 2))) * (g * shiftX f₁ ^ (k % 2) * shiftX f₂ ^ (k / 2)) by ring,
    ← pow_add, show k % 2 + 2 * (k / 2) = k by omega]

/-- Lower-triangularity: if `f₁(0) = 0` and `f₂(0) = 0`, then `sprugnoliArray g f₁ f₂ n k = 0` for
`n < k`. -/
theorem sprugnoliArray_eq_zero_of_lt (g : R⟦X⟧) {f₁ f₂ : R⟦X⟧}
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) {n k : ℕ} (hnk : n < k) :
    sprugnoliArray g f₁ f₂ n k = 0 := by
  rw [sprugnoliArray_apply, sprugnoli_col_eq_X_pow_mul g hf₁ hf₂ k, coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hnk)]

private lemma sprugnoliArray_diag (g : R⟦X⟧) {f₁ f₂ : R⟦X⟧}
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) (k : ℕ) :
    sprugnoliArray g f₁ f₂ k k =
      constantCoeff g * coeff 1 f₁ ^ (k % 2) * coeff 1 f₂ ^ (k / 2) := by
  rw [sprugnoliArray_apply, sprugnoli_col_eq_X_pow_mul g hf₁ hf₂ k,
    show coeff k (X ^ k * (g * shiftX f₁ ^ (k % 2) * shiftX f₂ ^ (k / 2))) =
      coeff (0 + k) (X ^ k * (g * shiftX f₁ ^ (k % 2) * shiftX f₂ ^ (k / 2))) by rw [zero_add],
    coeff_X_pow_mul, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_pow, map_pow,
    constantCoeff_shiftX, constantCoeff_shiftX]

/-- Even-index diagonal formula `t_{2m, 2m} = g(0) ([x^1]f₂)^m` when `f₁(0) = 0` and `f₂(0) = 0`. -/
theorem sprugnoliArray_diag_two_mul (g : R⟦X⟧) {f₁ f₂ : R⟦X⟧}
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) (m : ℕ) :
    sprugnoliArray g f₁ f₂ (2 * m) (2 * m) = constantCoeff g * coeff 1 f₂ ^ m := by
  rw [sprugnoliArray_diag g hf₁ hf₂ (2 * m), Nat.mul_mod_right, pow_zero, mul_one,
    Nat.mul_div_right _ two_pos]

/-- Odd-index diagonal formula `t_{2m+1, 2m+1} = g(0) ([x^1]f₁) ([x^1]f₂)^m` when `f₁(0) = 0` and
`f₂(0) = 0`. -/
theorem sprugnoliArray_diag_two_mul_add_one (g : R⟦X⟧) {f₁ f₂ : R⟦X⟧}
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) (m : ℕ) :
    sprugnoliArray g f₁ f₂ (2 * m + 1) (2 * m + 1) =
      constantCoeff g * coeff 1 f₁ * coeff 1 f₂ ^ m := by
  rw [sprugnoliArray_diag g hf₁ hf₂ (2 * m + 1), show (2 * m + 1) % 2 = 1 by omega, pow_one,
    show (2 * m + 1) / 2 = m by omega]

namespace SprugnoliGroup
/-- Every even diagonal entry `t_{2m, 2m}` of `A : SprugnoliGroup R` is a unit in `R`. -/
theorem isUnit_sprugnoliArray_diag_two_mul (A : SprugnoliGroup R) (m : ℕ) :
    IsUnit (sprugnoliArray A.g A.f₁ A.f₂ (2 * m) (2 * m)) := by
  rw [sprugnoliArray_diag_two_mul A.g A.constantCoeff_f₁ A.constantCoeff_f₂ m]
  exact A.isUnit_constantCoeff_g.mul (A.isUnit_coeff_one_f₂.pow m)

/-- Every odd diagonal entry `t_{2m+1, 2m+1}` of `A : SprugnoliGroup R` is a unit in `R`. -/
theorem isUnit_sprugnoliArray_diag_two_mul_add_one (A : SprugnoliGroup R) (m : ℕ) :
    IsUnit (sprugnoliArray A.g A.f₁ A.f₂ (2 * m + 1) (2 * m + 1)) := by
  rw [sprugnoliArray_diag_two_mul_add_one A.g A.constantCoeff_f₁ A.constantCoeff_f₂ m]
  exact (A.isUnit_constantCoeff_g.mul A.isUnit_coeff_one_f₁).mul (A.isUnit_coeff_one_f₂.pow m)
end SprugnoliGroup

/-- Bundled infinite lower-triangular matrix `S(g, f₁, f₂)` when `f₁(0) = 0` and `f₂(0) = 0`. -/
def sprugnoliLowerTriangular (g f₁ f₂ : R⟦X⟧)
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) : Matrix.LowerTriangularInf R where
  entry := sprugnoliArray g f₁ f₂
  entry_eq_zero_of_lt hnk := sprugnoliArray_eq_zero_of_lt g hf₁ hf₂ hnk

@[simp] theorem sprugnoliLowerTriangular_entry (g f₁ f₂ : R⟦X⟧)
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) (n k : ℕ) :
    (sprugnoliLowerTriangular g f₁ f₂ hf₁ hf₂).entry n k =
      coeff n (g * f₁ ^ (k % 2) * (X * f₂) ^ (k / 2)) := by rfl

@[simp] theorem truncAlgHom_sprugnoliLowerTriangular (N : ℕ) (g f₁ f₂ : R⟦X⟧)
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) :
    Matrix.LowerTriangularInf.truncAlgHom R N (sprugnoliLowerTriangular g f₁ f₂ hf₁ hf₂) =
      sprugnoliTrunc N g f₁ f₂ := by
  ext i j
  rw [Matrix.LowerTriangularInf.truncAlgHom_apply, sprugnoliLowerTriangular_entry,
    sprugnoliTrunc_apply]

/-- In `MvPowerSeries (Fin 2) R`, `1 - y^2 x f₂(x)` is unconditionally a multiplicative unit. -/
theorem isUnit_one_sub_bivY_sq_mul_bivX (f₂ : R⟦X⟧) : IsUnit (1 - bivY ^ 2 * bivX (X * f₂)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_pow,
    constantCoeff_bivY, zero_pow two_ne_zero, zero_mul, sub_zero]; exact isUnit_one

/-- Denominator-cleared bivariate generating function identity:
`(1 - y^2 x f₂(x)) \mathcal{B}_{S(g, f₁, f₂)}(x, y) = g(x) (1 + y f₁(x))`. -/
theorem one_sub_bivY_sq_mul_bivX_mul_bivGenFun_sprugnoliArray (g f₁ f₂ : R⟦X⟧) :
    (1 - bivY ^ 2 * bivX (X * f₂)) * bivGenFun (sprugnoliArray g f₁ f₂) =
      bivX g * (1 + bivY * bivX f₁) := by
  refine bivSeries_ext fun n k ↦ ?_
  have hrhs : bivX g * (1 + bivY * bivX f₁) = bivX g + bivY ^ 1 * bivX (g * f₁) := by
    rw [map_mul, pow_one]; ring
  rw [sub_mul, one_mul, mul_assoc, hrhs, map_sub, map_add, coeff_bivGenFun, coeff_bivX,
    coeff_bivY_pow_mul, coeff_bivY_pow_mul]
  rcases k with _ | _ | m
  · simp
  · rw [ite_eq_right (by omega), sub_zero, ite_eq_right (by omega), zero_add,
      ite_eq_left (by omega), Nat.sub_self, coeff_bivX, ite_eq_left rfl, sprugnoliArray_apply]; simp
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), zero_add,
      show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      coeff_bivX_mul_bivGenFun, coeff_bivX, ite_eq_right (Nat.succ_ne_zero m)]
    simp_rw [sprugnoliArray_apply]
    rw [← coeff_mul, show (m + 1 + 1) % 2 = m % 2 by omega,
      show (m + 1 + 1) / 2 = m / 2 + 1 by omega, pow_succ,
      show g * f₁ ^ (m % 2) * ((X * f₂) ^ (m / 2) * (X * f₂)) =
        (X * f₂) * (g * f₁ ^ (m % 2) * (X * f₂) ^ (m / 2)) by ring, sub_self]

/-- Rational bivariate generating function `\mathcal{B}_{S(g, f₁, f₂)}(x, y) =
g(x) (1 + y f₁(x)) (1 - y^2 x f₂(x))⁻¹`. -/
theorem bivGenFun_sprugnoliArray (g f₁ f₂ : R⟦X⟧) :
    bivGenFun (sprugnoliArray g f₁ f₂) =
      bivX g * (1 + bivY * bivX f₁) * Ring.inverse (1 - bivY ^ 2 * bivX (X * f₂)) := by
  have hu := isUnit_one_sub_bivY_sq_mul_bivX f₂
  exact hu.mul_left_cancel (by
    rw [one_sub_bivY_sq_mul_bivX_mul_bivGenFun_sprugnoliArray, mul_left_comm,
      Ring.mul_inverse_cancel _ hu, mul_one])

/-- Specialization of `bivGenFun_sprugnoliArray` at `f₂ = X`. -/
theorem bivGenFun_sprugnoliArray_X (g f₁ : R⟦X⟧) :
    bivGenFun (sprugnoliArray g f₁ X) =
      bivX g * (1 + bivY * bivX f₁) * Ring.inverse (1 - bivY ^ 2 * bivX X ^ 2) := by
  rw [bivGenFun_sprugnoliArray, ← sq X, map_pow]

/-- For every `f₂ : R⟦X⟧`, `1 - X * f₂` belongs to `orderSet R 0` (hence is a unit in `R⟦X⟧`). -/
theorem one_sub_X_mul_mem_orderSet_zero (f₂ : R⟦X⟧) : (1 - X * f₂) ∈ orderSet R 0 :=
  mem_orderSet_zero_iff_isUnit.mpr (isUnit_one_sub_of_constantCoeff_eq_zero (by simp))

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (φ : ℕ → M) (K : ℕ) :
    ∑ k ∈ Finset.range (2 * K), φ k =
      ∑ m ∈ Finset.range K, φ (2 * m) + ∑ m ∈ Finset.range K, φ (2 * m + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]; abel

private lemma sum_range_parity_of_eq_zero_of_lt {M : Type*} [AddCommMonoid M] (φ : ℕ → M) (n : ℕ)
    (hvan : ∀ k, n < k → φ k = 0) :
    ∑ k ∈ Finset.range (n + 1), φ k =
      ∑ m ∈ Finset.range (n + 1), φ (2 * m) + ∑ m ∈ Finset.range (n + 1), φ (2 * m + 1) := by
  rw [← sum_range_two_mul φ (n + 1)]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkn ↦
    hvan k (by simp only [Finset.mem_range] at hkn; omega)

/-- Denominator-cleared row-sum generating function identity for `sprugnoliArray g f₁ f₂`:
`(1 - X * f₂) * rowSumSeries (sprugnoliArray g f₁ f₂) = g * (1 + f₁)`. -/
theorem one_sub_X_mul_mul_rowSumSeries_sprugnoliArray (g : R⟦X⟧) {f₁ f₂ : R⟦X⟧}
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) :
    (1 - X * f₂) * rowSumSeries (sprugnoliArray g f₁ f₂) = g * (1 + f₁) := by
  have h0 : constantCoeff (X * f₂) = 0 := by simp
  have hadd : rowSumSeries (sprugnoliArray g f₁ f₂) =
      rowSumSeries (riordanCoeff g (X * f₂)) + rowSumSeries (riordanCoeff (g * f₁) (X * f₂)) := by
    ext n; rw [map_add, coeff_rowSumSeries, coeff_rowSumSeries, coeff_rowSumSeries,
      sum_range_parity_of_eq_zero_of_lt _ n (fun k hk ↦ sprugnoliArray_eq_zero_of_lt g hf₁ hf₂ hk)]
    simp only [sprugnoliArray_two_mul, sprugnoliArray_two_mul_add_one, riordanCoeff_eq]
  rw [hadd, mul_add, one_sub_mul_rowSumSeries_riordanCoeff g h0,
    one_sub_mul_rowSumSeries_riordanCoeff (g * f₁) h0, mul_add, mul_one]

/-- Rational row-sum generating function `rowSumSeries (sprugnoliArray g f₁ f₂) =
g * (1 + f₁) * Ring.inverse (1 - X * f₂)` when `f₁(0) = 0` and `f₂(0) = 0`. -/
theorem rowSumSeries_sprugnoliArray (g : R⟦X⟧) {f₁ f₂ : R⟦X⟧}
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) :
    rowSumSeries (sprugnoliArray g f₁ f₂) = g * (1 + f₁) * Ring.inverse (1 - X * f₂) := by
  have hu := mem_orderSet_zero_iff_isUnit.mp (one_sub_X_mul_mem_orderSet_zero f₂)
  exact hu.mul_left_cancel (by
    rw [one_sub_X_mul_mul_rowSumSeries_sprugnoliArray g hf₁ hf₂, mul_left_comm,
      Ring.mul_inverse_cancel _ hu, mul_one])

end ArrayProperties

/-! ### 3. Fundamental Theorem of Sprugnoli Arrays -/

section FTSA
variable {R : Type*} [CommRing R]

/-- Weighted bisection-composition operator `(g, f₁, f₂) · h` on `R⟦X⟧`. -/
def sprugnoliAct (g f₁ f₂ h : R⟦X⟧) : R⟦X⟧ :=
  g * (evenBisect h).subst (X * f₂) + g * f₁ * (oddBisect h).subst (X * f₂)

/-- Definitional expansion of `PowerSeries.sprugnoliAct`. -/
theorem sprugnoliAct_def (g f₁ f₂ h : R⟦X⟧) :
    sprugnoliAct g f₁ f₂ h =
      g * (evenBisect h).subst (X * f₂) + g * f₁ * (oddBisect h).subst (X * f₂) := by rfl

/-- **Fundamental Theorem of Sprugnoli Arrays**: when `f₁(0) = 0` and `f₂(0) = 0`, multiplying
`sprugnoliArray g f₁ f₂` by the coefficients of `h` extracts the coefficients of `sprugnoliAct`. -/
theorem sum_sprugnoliArray_mul_coeff (g f₁ f₂ h : R⟦X⟧)
    (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), sprugnoliArray g f₁ f₂ n k * coeff k h =
      coeff n (sprugnoliAct g f₁ f₂ h) := by
  have hXf₂ : constantCoeff (X * f₂) = 0 := by simp
  rw [sum_range_parity_of_eq_zero_of_lt _ n (fun k hk ↦ by
    rw [sprugnoliArray_eq_zero_of_lt g hf₁ hf₂ hk, zero_mul])]
  simp_rw [sprugnoliArray_two_mul, sprugnoliArray_two_mul_add_one, ← coeff_evenBisect,
    ← coeff_oddBisect, ← riordanCoeff_eq]
  rw [sum_riordanCoeff_mul_coeff hXf₂ (evenBisect h) n,
    sum_riordanCoeff_mul_coeff hXf₂ (oddBisect h) n, ← map_add, ← sprugnoliAct_def]

/-- `PowerSeries.sprugnoliAct g f₁ f₂` bundled as an `R`-linear endomorphism of `R⟦X⟧`. -/
def sprugnoliActLinearMap (g f₁ f₂ : R⟦X⟧) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun := sprugnoliAct g f₁ f₂
  map_add' u v := by
    have hXf₂ : HasSubst (X * f₂) := .of_constantCoeff_zero' (by simp)
    simp only [sprugnoliAct_def, map_add, subst_add hXf₂]; ring
  map_smul' r u := by
    have he : (evenBisect (r • u)).subst (X * f₂) = r • (evenBisect u).subst (X * f₂) := by
      rw [LinearMap.map_smul, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp)), map_smul,
        coe_substAlgHom]
    have ho : (oddBisect (r • u)).subst (X * f₂) = r • (oddBisect u).subst (X * f₂) := by
      rw [LinearMap.map_smul, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp)), map_smul,
        coe_substAlgHom]
    rw [RingHom.id_apply, sprugnoliAct_def, sprugnoliAct_def, he, ho, mul_smul_comm,
      mul_smul_comm, smul_add]

@[simp] theorem sprugnoliActLinearMap_apply (g f₁ f₂ h : R⟦X⟧) :
    sprugnoliActLinearMap g f₁ f₂ h = sprugnoliAct g f₁ f₂ h := by rfl

/-- Even-multiplier rule: `sprugnoliAct g f₁ f₂ (p * expand 2 two_ne_zero a) =
sprugnoliAct g f₁ f₂ p * a.subst (X * f₂)`. -/
theorem sprugnoliAct_mul_expand_two (g f₁ f₂ p a : R⟦X⟧) :
    sprugnoliAct g f₁ f₂ (p * expand 2 two_ne_zero a) =
      sprugnoliAct g f₁ f₂ p * a.subst (X * f₂) := by
  have hXf₂ : HasSubst (X * f₂) := .of_constantCoeff_zero' (by simp)
  rw [sprugnoliAct_def, sprugnoliAct_def, evenBisect_mul_expand_two, oddBisect_mul_expand_two,
    subst_mul hXf₂, subst_mul hXf₂]; ring

/-- Identity series evaluation `sprugnoliAct g f₁ f₂ 1 = g`. -/
@[simp] theorem sprugnoliAct_one (g f₁ f₂ : R⟦X⟧) : sprugnoliAct g f₁ f₂ 1 = g := by
  rw [sprugnoliAct_def, evenBisect_one, oddBisect_one, subst_one, subst_zero, mul_one, mul_zero,
    add_zero]

/-- Indeterminate evaluation `sprugnoliAct g f₁ f₂ X = g * f₁`. -/
@[simp] theorem sprugnoliAct_X (g f₁ f₂ : R⟦X⟧) : sprugnoliAct g f₁ f₂ X = g * f₁ := by
  rw [sprugnoliAct_def, evenBisect_X, oddBisect_X, subst_zero, subst_one, mul_zero, mul_one,
    zero_add]

/-- Even parity specialization `sprugnoliAct g f₁ f₂ (expand 2 u) = g * u.subst (X * f₂)`. -/
theorem sprugnoliAct_expand_two (g f₁ f₂ u : R⟦X⟧) :
    sprugnoliAct g f₁ f₂ (expand 2 two_ne_zero u) = g * u.subst (X * f₂) := by
  simpa only [one_mul, sprugnoliAct_one] using sprugnoliAct_mul_expand_two g f₁ f₂ 1 u

/-- Odd parity specialization for `sprugnoliAct g f₁ f₂ (X * expand 2 two_ne_zero v)`. -/
theorem sprugnoliAct_X_mul_expand_two (g f₁ f₂ v : R⟦X⟧) :
    sprugnoliAct g f₁ f₂ (X * expand 2 two_ne_zero v) = g * f₁ * v.subst (X * f₂) := by
  simpa only [sprugnoliAct_X] using sprugnoliAct_mul_expand_two g f₁ f₂ X v

@[simp] theorem sprugnoliAct_X_X (g h : R⟦X⟧) : sprugnoliAct g X X h = g * h := by
  rw [sprugnoliAct_def, ← sq X, subst_X_sq_eq_expand_two, subst_X_sq_eq_expand_two,
    show g * expand 2 two_ne_zero (evenBisect h) + g * X * expand 2 two_ne_zero (oddBisect h) =
      g * (expand 2 two_ne_zero (evenBisect h) + X * expand 2 two_ne_zero (oddBisect h)) by ring,
    expand_two_evenBisect_add_X_mul_expand_two_oddBisect]

end FTSA

/-! ### 4. The Sprugnoli Group, Inverse Formula, Square-Root Bridge, and Appell Embedding -/

section SprugnoliGroupTheory
variable {R : Type*} [CommRing R]

/-- For `f₂ ∈ oddOrderOneSet R`, `evenBisect (X * f₂)` belongs to `orderSet R 1`. -/
theorem oddOrderOneSet_evenBisect_X_mul_mem_orderSet_one {f₂ : R⟦X⟧} (hf₂ : f₂ ∈ oddOrderOneSet R) :
    evenBisect (X * f₂) ∈ orderSet R 1 := by
  rw [evenBisect_X_mul]
  exact X_mul_mem_orderSet_succ (mem_oddOrderOneSet_iff_oddBisect_mem_orderSet_zero.mp hf₂).2

/-- For `f₂ ∈ oddOrderOneSet R`, `coeff 1 (evenBisect (X * f₂))` is a unit. -/
theorem oddOrderOneSet_isUnit_coeff_one_evenBisect_X_mul {f₂ : R⟦X⟧} (hf₂ : f₂ ∈ oddOrderOneSet R) :
    IsUnit (coeff 1 (evenBisect (X * f₂))) :=
  (mem_orderSet_one_iff.mp (oddOrderOneSet_evenBisect_X_mul_mem_orderSet_one hf₂)).2

/-- For `ψ ∈ oddOrderOneSet R`, `coeff 1 ψ` is a unit. -/
theorem oddOrderOneSet_isUnit_coeff_one {ψ : R⟦X⟧} (hψ : ψ ∈ oddOrderOneSet R) :
    IsUnit (coeff 1 ψ) :=
  (mem_orderSet_one_iff.mp (mem_oddOrderOneSet_iff.mp hψ).1).2

private lemma X_mul_eq_expand_two_evenBisect_X_mul {f₂ : R⟦X⟧} (hf₂ : f₂.IsOdd) :
    X * f₂ = expand 2 two_ne_zero (evenBisect (X * f₂)) :=
  isEven_iff_eq_expand_two_evenBisect.mp (isOdd_X.mul hf₂)

private lemma sprugnoliAct_mem_orderSet_zero {g f₁ : R⟦X⟧} (f₂ : R⟦X⟧) {u : R⟦X⟧}
    (hg : g ∈ orderSet R 0) (hf₁ : constantCoeff f₁ = 0) (hu : u ∈ orderSet R 0) :
    sprugnoliAct g f₁ f₂ u ∈ orderSet R 0 := by
  rw [mem_orderSet_zero_iff] at hg hu ⊢
  rw [sprugnoliAct_def, map_add, map_mul, map_mul, map_mul, hf₁, mul_zero, zero_mul, add_zero,
    constantCoeff_subst_of_constantCoeff_eq_zero (by simp), constantCoeff_evenBisect]
  exact hg.mul hu

private lemma sprugnoliAct_mem_orderSet_one {g f₁ f₂ w : R⟦X⟧}
    (hg : g ∈ orderSet R 0) (hf₁ : f₁ ∈ orderSet R 1) (hf₂ : constantCoeff f₂ = 0)
    (hw : w ∈ orderSet R 1) : sprugnoliAct g f₁ f₂ w ∈ orderSet R 1 := by
  obtain ⟨hw0, hw1⟩ := mem_orderSet_one_iff.mp hw
  have hXf₂ : constantCoeff (X * f₂) = 0 := by simp
  have h1X : coeff 1 (X * f₂) = 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, hf₂]
  have he0 : constantCoeff ((evenBisect w).subst (X * f₂)) = 0 := by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero hXf₂, constantCoeff_evenBisect, hw0]
  have he1 : coeff 1 ((evenBisect w).subst (X * f₂)) = 0 := by
    rw [coeff_one_subst_of_constantCoeff_eq_zero hXf₂, h1X, mul_zero]
  have hodd : (oddBisect w).subst (X * f₂) ∈ orderSet R 0 :=
    subst_mem_orderSet_zero (mem_orderSet_zero_iff.mpr (by rwa [constantCoeff_oddBisect])) hXf₂
  have hQ : g * f₁ * (oddBisect w).subst (X * f₂) ∈ orderSet R 1 := by
    simpa only [zero_add, add_zero] using mul_mem_orderSet (mul_mem_orderSet hg hf₁) hodd
  obtain ⟨hQ0, hQ1⟩ := mem_orderSet_one_iff.mp hQ
  rw [mem_orderSet_one_iff, sprugnoliAct_def]
  refine ⟨by rw [map_add, map_mul, he0, mul_zero, zero_add, hQ0], ?_⟩
  have hP1 : coeff 1 (g * (evenBisect w).subst (X * f₂)) = 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one]; simp [coeff_zero_eq_constantCoeff_apply, he0, he1]
  rwa [map_add, hP1, zero_add]

private lemma shiftX_expand_two_mem_oddOrderOneSet {w : R⟦X⟧} (hw : w ∈ orderSet R 1) :
    shiftX (expand 2 two_ne_zero w) ∈ oddOrderOneSet R := by
  obtain ⟨hw0, hw1⟩ := mem_orderSet_one_iff.mp hw
  have hexp : expand 2 two_ne_zero w = X * (X * expand 2 two_ne_zero (shiftX w)) := by
    conv_lhs => rw [← X_mul_shiftX_of_constantCoeff_eq_zero hw0]
    rw [map_mul, expand_X, sq, mul_assoc]
  rw [hexp, shiftX_X_mul]
  exact X_mul_expand_two_mem_oddOrderOneSet (mem_orderSet_zero_iff.mpr (by simpa using hw1))

namespace SprugnoliGroup

/-- Identity element `(1, X, X)` of `SprugnoliGroup R`. -/
instance instOne : One (SprugnoliGroup R) :=
  ⟨⟨1, X, X, one_mem_orderSet_zero, X_mem_orderSet_one, X_mem_oddOrderOneSet⟩⟩

@[simp] theorem one_g : (1 : SprugnoliGroup R).g = 1 := by rfl

@[simp] theorem one_f₁ : (1 : SprugnoliGroup R).f₁ = X := by rfl

@[simp] theorem one_f₂ : (1 : SprugnoliGroup R).f₂ = X := by rfl

private lemma mul_f₂_inner_eq (A B : SprugnoliGroup R) :
    sprugnoliAct A.g A.f₁ A.f₂ (B.g * X * B.f₂) *
        Ring.inverse (sprugnoliAct A.g A.f₁ A.f₂ B.g) =
      (evenBisect (X * B.f₂)).subst (X * A.f₂) := by
  have hG := mem_orderSet_zero_iff_isUnit.mp
    (sprugnoliAct_mem_orderSet_zero A.f₂ A.mem_orderSet_zero_g A.constantCoeff_f₁
      B.mem_orderSet_zero_g)
  rw [mul_assoc B.g X B.f₂]; nth_rw 1 [X_mul_eq_expand_two_evenBisect_X_mul B.isOdd_f₂]
  rw [sprugnoliAct_mul_expand_two, mul_right_comm, Ring.mul_inverse_cancel _ hG, one_mul]

/-- Sprugnoli product `(g, f₁, f₂) * (u, v₁, v₂)` on `SprugnoliGroup R`. -/
instance instMul : Mul (SprugnoliGroup R) where
  mul A B :=
    { g := sprugnoliAct A.g A.f₁ A.f₂ B.g
      f₁ := sprugnoliAct A.g A.f₁ A.f₂ (B.g * B.f₁) * Ring.inverse (sprugnoliAct A.g A.f₁ A.f₂ B.g)
      f₂ := shiftX (sprugnoliAct A.g A.f₁ A.f₂ (B.g * X * B.f₂) *
        Ring.inverse (sprugnoliAct A.g A.f₁ A.f₂ B.g))
      mem_orderSet_zero_g := by
        exact sprugnoliAct_mem_orderSet_zero A.f₂ A.mem_orderSet_zero_g A.constantCoeff_f₁
          B.mem_orderSet_zero_g
      mem_orderSet_one_f₁ := by
        have hG := sprugnoliAct_mem_orderSet_zero A.f₂ A.mem_orderSet_zero_g A.constantCoeff_f₁
          B.mem_orderSet_zero_g
        have hP₁ := sprugnoliAct_mem_orderSet_one A.mem_orderSet_zero_g A.mem_orderSet_one_f₁
          A.constantCoeff_f₂ (by
            simpa only [zero_add] using
              mul_mem_orderSet B.mem_orderSet_zero_g B.mem_orderSet_one_f₁)
        simpa only [add_zero] using mul_mem_orderSet hP₁ (ringInverse_mem_orderSet_zero hG)
      mem_oddOrderOneSet_f₂ := by
        have hU := oddOrderOneSet_evenBisect_X_mul_mem_orderSet_one A.mem_oddOrderOneSet_f₂
        have hV := oddOrderOneSet_evenBisect_X_mul_mem_orderSet_one B.mem_oddOrderOneSet_f₂
        rw [mul_f₂_inner_eq, X_mul_eq_expand_two_evenBisect_X_mul A.isOdd_f₂,
          ← subst_X_sq_eq_expand_two,
          ← subst_subst_of_constantCoeff_eq_zero (mem_orderSet_one_iff.mp hU).1 (by simp),
          subst_X_sq_eq_expand_two]
        exact shiftX_expand_two_mem_oddOrderOneSet (subst_mem_orderSet_one hV hU) }

@[simp] theorem mul_g (A B : SprugnoliGroup R) :
    (A * B).g = sprugnoliAct A.g A.f₁ A.f₂ B.g := by rfl

theorem mul_f₁ (A B : SprugnoliGroup R) :
    (A * B).f₁ = sprugnoliAct A.g A.f₁ A.f₂ (B.g * B.f₁) *
      Ring.inverse (sprugnoliAct A.g A.f₁ A.f₂ B.g) := by rfl

theorem mul_f₂ (A B : SprugnoliGroup R) :
    (A * B).f₂ = shiftX (sprugnoliAct A.g A.f₁ A.f₂ (B.g * X * B.f₂) *
      Ring.inverse (sprugnoliAct A.g A.f₁ A.f₂ B.g)) := by rfl

/-- Simplified third-coordinate product formula:
`(A * B).f₂ = shiftX ((evenBisect (X * B.f₂)).subst (X * A.f₂))`. -/
theorem mul_f₂_eq_shiftX_subst (A B : SprugnoliGroup R) :
    (A * B).f₂ = shiftX ((evenBisect (X * B.f₂)).subst (X * A.f₂)) := by
  rw [mul_f₂, mul_f₂_inner_eq]

/-- Closure of `f₂ = X` under the Sprugnoli product. -/
theorem mul_f₂_of_eq_X {A B : SprugnoliGroup R} (hA : A.f₂ = X) (hB : B.f₂ = X) :
    (A * B).f₂ = X := by
  have hev : evenBisect (X * X : R⟦X⟧) = X := by
    rw [← sq X, ← expand_X 2 two_ne_zero, evenBisect_expand_two]
  rw [mul_f₂_eq_shiftX_subst, hA, hB, hev, X_subst_of_constantCoeff_eq_zero (by simp),
    shiftX_X_mul]

/-- Infinite lower-triangular matrix representation `S(A) ∈ Matrix.LowerTriangularInf R`. -/
def toLowerTriangular (A : SprugnoliGroup R) : Matrix.LowerTriangularInf R :=
  sprugnoliLowerTriangular A.g A.f₁ A.f₂ A.constantCoeff_f₁ A.constantCoeff_f₂

@[simp] theorem toLowerTriangular_entry (A : SprugnoliGroup R) (n k : ℕ) :
    A.toLowerTriangular.entry n k = coeff n (A.g * A.f₁ ^ (k % 2) * (X * A.f₂) ^ (k / 2)) := by rfl

@[simp] theorem truncAlgHom_toLowerTriangular (N : ℕ) (A : SprugnoliGroup R) :
    Matrix.LowerTriangularInf.truncAlgHom R N A.toLowerTriangular =
      sprugnoliTrunc N A.g A.f₁ A.f₂ := by
  ext i j
  rw [Matrix.LowerTriangularInf.truncAlgHom_apply, toLowerTriangular_entry, sprugnoliTrunc_apply]

/-- The identity Sprugnoli triple `(1, X, X)` maps to `1 : Matrix.LowerTriangularInf R`. -/
@[simp] theorem toLowerTriangular_one : (1 : SprugnoliGroup R).toLowerTriangular = 1 := by
  ext n k; rw [toLowerTriangular_entry, one_g, one_f₁, one_f₂, ← sprugnoliArray_apply,
    sprugnoliArray_one_X_X, Matrix.LowerTriangularInf.one_entry]

/-- Matrix multiplication compatibility: `(A * B).toLowerTriangular =
A.toLowerTriangular * B.toLowerTriangular`. -/
theorem toLowerTriangular_mul (A B : SprugnoliGroup R) :
    (A * B).toLowerTriangular = A.toLowerTriangular * B.toLowerTriangular := by
  ext n k; rw [Matrix.LowerTriangularInf.mul_entry]
  simp_rw [toLowerTriangular_entry, ← sprugnoliArray_apply A.g A.f₁ A.f₂]
  rw [sum_sprugnoliArray_mul_coeff A.g A.f₁ A.f₂ _ A.constantCoeff_f₁ A.constantCoeff_f₂ n]
  have hXf₂ : HasSubst (X * A.f₂) := .of_constantCoeff_zero' (by simp)
  have hXF₂ : X * (A * B).f₂ = (evenBisect (X * B.f₂)).subst (X * A.f₂) := by
    rw [mul_f₂_eq_shiftX_subst, X_mul_shiftX_of_constantCoeff_eq_zero]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (by simp), constantCoeff_evenBisect]; simp
  have hpow : (X * B.f₂) ^ (k / 2) = expand 2 two_ne_zero (evenBisect (X * B.f₂) ^ (k / 2)) := by
    rw [map_pow, ← X_mul_eq_expand_two_evenBisect_X_mul B.isOdd_f₂]
  have hlead : sprugnoliAct A.g A.f₁ A.f₂ (B.g * B.f₁ ^ (k % 2)) =
      (A * B).g * (A * B).f₁ ^ (k % 2) := by
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [hk, pow_zero, pow_zero, mul_one, mul_one, mul_g]
    · rw [hk, pow_one, pow_one, mul_f₁, ← mul_g, mul_left_comm,
        Ring.mul_inverse_cancel _ (A * B).isUnit_g, mul_one]
  rw [hpow, sprugnoliAct_mul_expand_two, subst_pow hXf₂, ← hXF₂, hlead]

/-- Principal `N × N` matrix multiplication law for Sprugnoli truncations. -/
theorem trunc_mul (N : ℕ) (A B : SprugnoliGroup R) :
    sprugnoliTrunc N (A * B).g (A * B).f₁ (A * B).f₂ =
      sprugnoliTrunc N A.g A.f₁ A.f₂ * sprugnoliTrunc N B.g B.f₁ B.f₂ := by
  rw [← truncAlgHom_toLowerTriangular, toLowerTriangular_mul, map_mul,
    truncAlgHom_toLowerTriangular, truncAlgHom_toLowerTriangular]

/-- Faithfulness: `toLowerTriangular : SprugnoliGroup R → Matrix.LowerTriangularInf R` is
injective. -/
theorem toLowerTriangular_injective : Function.Injective (toLowerTriangular (R := R)) := by
  intro A B h
  have hentry (n k : ℕ) := congrArg (fun M : Matrix.LowerTriangularInf R ↦ M.entry n k) h
  have hg : A.g = B.g := ext fun n ↦ by simpa [toLowerTriangular_entry] using hentry n 0
  have hgf₁ : A.g * A.f₁ = B.g * B.f₁ := ext fun n ↦ by
    simpa [toLowerTriangular_entry] using hentry n 1
  have hf₁ : A.f₁ = B.f₁ := A.isUnit_g.mul_left_cancel (hg ▸ hgf₁)
  have hgXf₂ : A.g * (X * A.f₂) = B.g * (X * B.f₂) := ext fun n ↦ by
    simpa [toLowerTriangular_entry] using hentry n 2
  have hXf₂ : X * A.f₂ = X * B.f₂ := A.isUnit_g.mul_left_cancel (hg ▸ hgXf₂)
  exact SprugnoliGroup.ext hg hf₁ (by rw [← shiftX_X_mul A.f₂, hXf₂, shiftX_X_mul])

/-- Joint faithfulness of principal `N × N` truncations (`N ≥ 1`) on `SprugnoliGroup R`. -/
theorem forall_sprugnoliTrunc_eq_iff {A B : SprugnoliGroup R} :
    (∀ N ≥ 1, sprugnoliTrunc N A.g A.f₁ A.f₂ = sprugnoliTrunc N B.g B.f₁ B.f₂) ↔ A = B := by
  refine ⟨fun h ↦ toLowerTriangular_injective (Matrix.LowerTriangularInf.ext_of_trunc fun N ↦ ?_),
    fun h _ _ ↦ h ▸ rfl⟩
  rcases N with _ | m
  · exact Matrix.ext fun i _ ↦ Fin.elim0 i
  · simpa only [truncAlgHom_toLowerTriangular] using h (m + 1) (Nat.succ_pos m)

/-- Monoid structure on `SprugnoliGroup R`, pulled back along `toLowerTriangular`. -/
instance instMonoid : Monoid (SprugnoliGroup R) where
  mul_assoc A B C := toLowerTriangular_injective <| by
    rw [toLowerTriangular_mul, toLowerTriangular_mul, mul_assoc, ← toLowerTriangular_mul,
      ← toLowerTriangular_mul]
  one_mul A := toLowerTriangular_injective <| by
    rw [toLowerTriangular_mul, toLowerTriangular_one, one_mul]
  mul_one A := toLowerTriangular_injective <| by
    rw [toLowerTriangular_mul, toLowerTriangular_one, mul_one]

/-- Appell triple `(g, X, X) ∈ SprugnoliGroup R` associated to `g ∈ orderSet R 0`. -/
def appell (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : SprugnoliGroup R :=
  ⟨g, X, X, hg, X_mem_orderSet_one, X_mem_oddOrderOneSet⟩

@[simp] theorem appell_g (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : (appell g hg).g = g := by rfl

@[simp] theorem appell_f₁ (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : (appell g hg).f₁ = X := by rfl

@[simp] theorem appell_f₂ (g : R⟦X⟧) (hg : g ∈ orderSet R 0) : (appell g hg).f₂ = X := by rfl

/-- The identity Appell triple `appell 1 ...` equals `1`. -/
@[simp] theorem appell_one : appell (1 : R⟦X⟧) one_mem_orderSet_zero = 1 := by rfl

/-- Multiplicativity of `SprugnoliGroup.appell`. -/
theorem appell_mul {g u : R⟦X⟧} (hg : g ∈ orderSet R 0) (hu : u ∈ orderSet R 0) :
    appell g hg * appell u hu = appell (g * u) (mul_mem_orderSet hg hu) := by
  have hgu : IsUnit (g * u) := mem_orderSet_zero_iff_isUnit.mp (mul_mem_orderSet hg hu)
  ext1
  · simp
  · simp only [mul_f₁, appell_g, appell_f₁, appell_f₂, sprugnoliAct_X_X]
    rw [show g * (u * X) * Ring.inverse (g * u) = X * (g * u * Ring.inverse (g * u)) by ring,
      Ring.mul_inverse_cancel _ hgu, mul_one]
  · exact mul_f₂_of_eq_X rfl rfl

/-- For `A : SprugnoliGroup R`, `evenBisect (X * A.f₂)` belongs to `orderSet R 1`. -/
theorem mem_orderSet_one_evenBisect_X_mul_f₂ (A : SprugnoliGroup R) :
    evenBisect (X * A.f₂) ∈ orderSet R 1 :=
  oddOrderOneSet_evenBisect_X_mul_mem_orderSet_one A.mem_oddOrderOneSet_f₂

/-- For `A : SprugnoliGroup R`, `coeff 1 (evenBisect (X * A.f₂))` is a unit in `R`. -/
theorem isUnit_coeff_one_evenBisect_X_mul_f₂ (A : SprugnoliGroup R) :
    IsUnit (coeff 1 (evenBisect (X * A.f₂))) :=
  oddOrderOneSet_isUnit_coeff_one_evenBisect_X_mul A.mem_oddOrderOneSet_f₂

private lemma mem_orderSet_zero_oddBisect_f₁_subst (A : SprugnoliGroup R) {s : R⟦X⟧}
    (hs : constantCoeff s = 0) : (oddBisect A.f₁).subst s ∈ orderSet R 0 :=
  subst_mem_orderSet_zero
    (mem_orderSet_zero_iff.mpr (by rw [constantCoeff_oddBisect]; exact A.isUnit_coeff_one_f₁)) hs

/-- For `w = (evenBisect (X * A.f₂)).substInvOfIsUnit ...`, `(oddBisect A.f₁).subst (expand 2 w)`
belongs to `orderSet R 0`. -/
theorem mem_orderSet_zero_oddBisect_f₁_subst_expand (A : SprugnoliGroup R) :
    (oddBisect A.f₁).subst (expand 2 two_ne_zero
      ((evenBisect (X * A.f₂)).substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂)) ∈
      orderSet R 0 :=
  A.mem_orderSet_zero_oddBisect_f₁_subst
    (by rw [constantCoeff_expand, constantCoeff_substInvOfIsUnit])

private lemma mem_orderSet_one_inv_f₁_formula (A : SprugnoliGroup R) {s : R⟦X⟧}
    (hs0 : constantCoeff s = 0) (hs1 : coeff 1 s = 0) :
    (X - (evenBisect A.f₁).subst s) * Ring.inverse ((oddBisect A.f₁).subst s) ∈ orderSet R 1 := by
  have he : X - (evenBisect A.f₁).subst s ∈ orderSet R 1 := mem_orderSet_one_iff.mpr
    ⟨by rw [map_sub, constantCoeff_X, constantCoeff_subst_of_constantCoeff_eq_zero hs0,
          constantCoeff_evenBisect, A.constantCoeff_f₁, sub_zero],
     by rw [map_sub, coeff_one_X, coeff_one_subst_of_constantCoeff_eq_zero hs0, hs1, mul_zero,
          sub_zero]; exact isUnit_one⟩
  simpa only [add_zero] using mul_mem_orderSet he
    (ringInverse_mem_orderSet_zero (A.mem_orderSet_zero_oddBisect_f₁_subst hs0))

private lemma substInv_evenBisect_X_mul_f₂_mem_orderSet_one (A : SprugnoliGroup R) :
    (evenBisect (X * A.f₂)).substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂ ∈
      orderSet R 1 :=
  mem_orderSet_one_iff.mpr ⟨constantCoeff_substInvOfIsUnit _ _,
    (coeff_one_substInvOfIsUnit _ A.isUnit_coeff_one_evenBisect_X_mul_f₂).symm ▸ Units.isUnit _⟩

/-- Normalized (`g = 1`) inverse factor `B₀` of `A : SprugnoliGroup R`, constructed from the
compositional inverse `w` of `evenBisect (X * A.f₂)`. -/
def invCore (A : SprugnoliGroup R) : SprugnoliGroup R :=
  let w := (evenBisect (X * A.f₂)).substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂
  let s := expand 2 two_ne_zero w
  { g := 1
    f₁ := (X - (evenBisect A.f₁).subst s) * Ring.inverse ((oddBisect A.f₁).subst s)
    f₂ := shiftX s
    mem_orderSet_zero_g := one_mem_orderSet_zero
    mem_orderSet_one_f₁ := by
      exact A.mem_orderSet_one_inv_f₁_formula
        (by rw [constantCoeff_expand, constantCoeff_substInvOfIsUnit])
        (coeff_expand_of_not_dvd 2 two_ne_zero w (by omega))
    mem_oddOrderOneSet_f₂ := by
      exact shiftX_expand_two_mem_oddOrderOneSet
        A.substInv_evenBisect_X_mul_f₂_mem_orderSet_one }

@[simp] theorem invCore_g (A : SprugnoliGroup R) : A.invCore.g = 1 := by rfl

theorem invCore_f₁ (A : SprugnoliGroup R) :
    A.invCore.f₁ = (X - (evenBisect A.f₁).subst (expand 2 two_ne_zero
      ((evenBisect (X * A.f₂)).substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂))) *
      Ring.inverse ((oddBisect A.f₁).subst (expand 2 two_ne_zero
        ((evenBisect (X * A.f₂)).substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂))) := by
  rfl

theorem invCore_f₂ (A : SprugnoliGroup R) :
    A.invCore.f₂ = shiftX (expand 2 two_ne_zero
      ((evenBisect (X * A.f₂)).substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂)) := by
  rfl

/-- Explicit inversion on `SprugnoliGroup R`: `A⁻¹ = A.invCore * appell (Ring.inverse A.g) ...`. -/
instance instInv : Inv (SprugnoliGroup R) where
  inv A := A.invCore *
    appell (Ring.inverse A.g) (ringInverse_mem_orderSet_zero A.mem_orderSet_zero_g)

/-- Explicit two-sided inverse factorization `A⁻¹ = A.invCore * appell (Ring.inverse A.g) ...`. -/
theorem inv_eq_invCore_mul_appell (A : SprugnoliGroup R) :
    A⁻¹ = A.invCore *
      appell (Ring.inverse A.g) (ringInverse_mem_orderSet_zero A.mem_orderSet_zero_g) := by rfl

private lemma appell_mul_normalized (A : SprugnoliGroup R) :
    appell A.g A.mem_orderSet_zero_g *
        ⟨1, A.f₁, A.f₂, one_mem_orderSet_zero, A.mem_orderSet_one_f₁, A.mem_oddOrderOneSet_f₂⟩ =
      A := by
  ext1
  · simp
  · rw [mul_f₁, appell_g, appell_f₁, appell_f₂, sprugnoliAct_X_X, sprugnoliAct_X_X, one_mul,
      mul_one, mul_right_comm, Ring.mul_inverse_cancel _ A.isUnit_g, one_mul]
  · rw [mul_f₂_eq_shiftX_subst, appell_f₂, ← sq X, subst_X_sq_eq_expand_two,
      ← X_mul_eq_expand_two_evenBisect_X_mul A.isOdd_f₂, shiftX_X_mul]

private lemma invCore_mul_normalized (A : SprugnoliGroup R) :
    A.invCore *
        ⟨1, A.f₁, A.f₂, one_mem_orderSet_zero, A.mem_orderSet_one_f₁, A.mem_oddOrderOneSet_f₂⟩ =
      1 := by
  let U := evenBisect (X * A.f₂)
  have hU0 := (mem_orderSet_one_iff.mp A.mem_orderSet_one_evenBisect_X_mul_f₂).1
  let w := U.substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂
  have hw0 : constantCoeff w = 0 := constantCoeff_substInvOfIsUnit _ _
  let s := expand 2 two_ne_zero w
  have hXv₂ : X * A.invCore.f₂ = s :=
    X_mul_shiftX_of_constantCoeff_eq_zero (by rw [constantCoeff_expand, hw0])
  have hu := mem_orderSet_zero_iff_isUnit.mp A.mem_orderSet_zero_oddBisect_f₁_subst_expand
  ext1
  · rw [mul_g, invCore_g, sprugnoliAct_one, one_g]
  · rw [mul_f₁, invCore_g, sprugnoliAct_one, Ring.inverse_one, mul_one, one_mul, sprugnoliAct_def,
      hXv₂, one_mul, one_mul, invCore_f₁, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one,
      add_sub_cancel, one_f₁]
  · rw [mul_f₂_eq_shiftX_subst, hXv₂,
      show s = w.subst (X ^ 2) from (subst_X_sq_eq_expand_two w).symm,
      ← subst_subst_of_constantCoeff_eq_zero hw0 (by simp) U,
      subst_substInvOfIsUnit_right U hU0 A.isUnit_coeff_one_evenBisect_X_mul_f₂,
      X_subst_of_constantCoeff_eq_zero (by simp), sq, shiftX_X_mul, one_f₂]

/-- Group structure on `SprugnoliGroup R` over an arbitrary commutative ring `R`. -/
instance instGroup : Group (SprugnoliGroup R) where
  inv_mul_cancel A := by
    let A₀ : SprugnoliGroup R :=
      ⟨1, A.f₁, A.f₂, one_mem_orderSet_zero, A.mem_orderSet_one_f₁, A.mem_oddOrderOneSet_f₂⟩
    have happ : appell (Ring.inverse A.g) (ringInverse_mem_orderSet_zero A.mem_orderSet_zero_g) *
        appell A.g A.mem_orderSet_zero_g = 1 := by
      rw [appell_mul]; ext1 <;> simp [Ring.inverse_mul_cancel A.g A.isUnit_g]
    calc
      A⁻¹ * A = (A.invCore * appell (Ring.inverse A.g)
            (ringInverse_mem_orderSet_zero A.mem_orderSet_zero_g)) *
          (appell A.g A.mem_orderSet_zero_g * A₀) := by
            rw [inv_eq_invCore_mul_appell, appell_mul_normalized]
      _ = A.invCore * (appell (Ring.inverse A.g)
            (ringInverse_mem_orderSet_zero A.mem_orderSet_zero_g) *
          appell A.g A.mem_orderSet_zero_g) * A₀ := by simp only [mul_assoc]
      _ = 1 := by rw [happ, mul_one, invCore_mul_normalized]

/-- Third coordinate of `A⁻¹`: `(A⁻¹).f₂ = shiftX (expand 2 two_ne_zero w)`. -/
theorem inv_f₂ (A : SprugnoliGroup R) :
    (A⁻¹).f₂ = shiftX (expand 2 two_ne_zero
      ((evenBisect (X * A.f₂)).substInvOfIsUnit A.isUnit_coeff_one_evenBisect_X_mul_f₂)) := by
  have hev : evenBisect (X * X : R⟦X⟧) = X := by
    rw [← sq X, ← expand_X 2 two_ne_zero, evenBisect_expand_two]
  rw [inv_eq_invCore_mul_appell, mul_f₂_eq_shiftX_subst, appell_f₂, hev,
    X_subst_of_constantCoeff_eq_zero (by simp), shiftX_X_mul, invCore_f₂]

/-- Inversion of Appell triples: `(appell g hg)⁻¹ = appell (Ring.inverse g) ...`. -/
theorem appell_inv {g : R⟦X⟧} (hg : g ∈ orderSet R 0) :
    (appell g hg)⁻¹ = appell (Ring.inverse g) (ringInverse_mem_orderSet_zero hg) :=
  mul_eq_one_iff_inv_eq.mp <| by
    rw [appell_mul]; ext1 <;> simp [Ring.mul_inverse_cancel g (mem_orderSet_zero_iff_isUnit.mp hg)]

/-- Monoid homomorphism `SprugnoliGroup R →* Matrix.LowerTriangularInf R`. -/
def toLowerTriangularHom : SprugnoliGroup R →* Matrix.LowerTriangularInf R where
  toFun := toLowerTriangular
  map_one' := toLowerTriangular_one
  map_mul' := toLowerTriangular_mul

@[simp] theorem toLowerTriangularHom_apply (A : SprugnoliGroup R) :
    toLowerTriangularHom A = A.toLowerTriangular := by rfl

/-- Principal `N × N` group homomorphism `SprugnoliGroup R →* GL (Fin N) R`. -/
def truncGLHom (N : ℕ) : SprugnoliGroup R →* Matrix.GeneralLinearGroup (Fin N) R :=
  ((Matrix.LowerTriangularInf.truncAlgHom R N).toMonoidHom.comp toLowerTriangularHom).toHomUnits

@[simp] theorem coe_truncGLHom (N : ℕ) (A : SprugnoliGroup R) :
    (truncGLHom N A : Matrix (Fin N) (Fin N) R) = sprugnoliTrunc N A.g A.f₁ A.f₂ := by
  change Matrix.LowerTriangularInf.truncAlgHom R N A.toLowerTriangular = _
  exact truncAlgHom_toLowerTriangular N A

/-- Scalar action of `SprugnoliGroup R` on `R⟦X⟧` via `PowerSeries.sprugnoliAct`. -/
instance instSMul : SMul (SprugnoliGroup R) R⟦X⟧ := ⟨fun A h ↦ sprugnoliAct A.g A.f₁ A.f₂ h⟩

theorem smul_def (A : SprugnoliGroup R) (h : R⟦X⟧) :
    A • h = sprugnoliAct A.g A.f₁ A.f₂ h := by rfl

/-- Distributive multiplicative action of `SprugnoliGroup R` on `R⟦X⟧` via `sprugnoliAct`. -/
instance instDistribMulAction : DistribMulAction (SprugnoliGroup R) R⟦X⟧ where
  one_smul h := by rw [smul_def, one_g, one_f₁, one_f₂, sprugnoliAct_X_X, one_mul]
  mul_smul A B h := ext fun n ↦ by
    rw [smul_def, ← sum_sprugnoliArray_mul_coeff (A * B).g (A * B).f₁ (A * B).f₂ h
      (A * B).constantCoeff_f₁ (A * B).constantCoeff_f₂ n, smul_def, smul_def,
      ← sum_sprugnoliArray_mul_coeff A.g A.f₁ A.f₂ _ A.constantCoeff_f₁ A.constantCoeff_f₂ n]
    simp_rw [sprugnoliArray_apply (A * B).g, ← toLowerTriangular_entry (A * B),
      toLowerTriangular_mul, Matrix.LowerTriangularInf.mul_entry, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := Nat.succ_le_succ (Finset.mem_range_succ_iff.mp hj)
    rw [← sum_sprugnoliArray_mul_coeff B.g B.f₁ B.f₂ h B.constantCoeff_f₁ B.constantCoeff_f₂ j,
      sprugnoliArray_apply A.g, ← toLowerTriangular_entry A, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono hjn)]
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [sprugnoliArray_apply B.g, ← toLowerTriangular_entry B, mul_assoc]
    · intro k _ hkj
      rw [B.toLowerTriangular.entry_eq_zero_of_lt (by simp only [Finset.mem_range] at hkj; omega),
        mul_zero, zero_mul]
  smul_zero A := by rw [smul_def, ← sprugnoliActLinearMap_apply, map_zero]
  smul_add A u v := by
    rw [smul_def, smul_def, smul_def, ← sprugnoliActLinearMap_apply, map_add,
      sprugnoliActLinearMap_apply, sprugnoliActLinearMap_apply]

/-- The action of `SprugnoliGroup R` on `R⟦X⟧` commutes with `R`-scalar multiplication. -/
instance instSMulCommClass : SMulCommClass (SprugnoliGroup R) R R⟦X⟧ where
  smul_comm A r h := by
    rw [smul_def, smul_def, ← sprugnoliActLinearMap_apply, map_smul, sprugnoliActLinearMap_apply]

/-- Symmetric `SMulCommClass R (SprugnoliGroup R) R⟦X⟧` instance. -/
instance instSMulCommClassSymm : SMulCommClass R (SprugnoliGroup R) R⟦X⟧ :=
  SMulCommClass.symm (SprugnoliGroup R) R R⟦X⟧

/-- Each `A : SprugnoliGroup R` acts on `R⟦X⟧` as an `R`-linear automorphism. -/
def actLinearEquiv (A : SprugnoliGroup R) : R⟦X⟧ ≃ₗ[R] R⟦X⟧ :=
  DistribMulAction.toLinearEquiv R R⟦X⟧ A

@[simp] theorem actLinearEquiv_apply (A : SprugnoliGroup R) (h : R⟦X⟧) :
    A.actLinearEquiv h = sprugnoliAct A.g A.f₁ A.f₂ h := by rfl

/-- Faithful group homomorphism `R⟦X⟧ˣ →* SprugnoliGroup R` sending `u` to `(u, X, X)`. -/
def unitsToSprugnoliHom : R⟦X⟧ˣ →* SprugnoliGroup R where
  toFun u := appell (u : R⟦X⟧) (mem_orderSet_zero_iff_isUnit.mpr u.isUnit)
  map_one' := by rfl
  map_mul' u v := (appell_mul (mem_orderSet_zero_iff_isUnit.mpr u.isUnit)
    (mem_orderSet_zero_iff_isUnit.mpr v.isUnit)).symm

@[simp] theorem unitsToSprugnoliHom_apply (u : R⟦X⟧ˣ) :
    unitsToSprugnoliHom u = appell (u : R⟦X⟧) (mem_orderSet_zero_iff_isUnit.mpr u.isUnit) := by
  rfl

/-- Injectivity of the Appell group homomorphism `unitsToSprugnoliHom`. -/
theorem unitsToSprugnoliHom_injective : Function.Injective (unitsToSprugnoliHom (R := R)) :=
  fun _ _ h ↦ Units.ext (congrArg SprugnoliGroup.g h)

/-- Lower-triangular bridge from `SprugnoliGroup.appell` to `RiordanArray.appell`. -/
theorem appell_toLowerTriangular_eq_riordanArray (g : R⟦X⟧) (hg : g ∈ orderSet R 0) :
    (appell g hg).toLowerTriangular =
      RiordanArray.toLowerTriangularHom (RiordanArray.appell g hg) := by
  ext n k
  rw [toLowerTriangular_entry, appell_g, appell_f₁, appell_f₂, ← sprugnoliArray_apply,
    RiordanArray.toLowerTriangularHom_apply, RiordanArray.toLowerTriangular_entry,
    RiordanArray.entry_def, RiordanArray.d_appell, RiordanArray.h_appell,
    TauCeti.FormalCoordinate.toPowerSeries_one, sprugnoliArray_apply, mul_assoc, ← sq X,
    ← pow_mul, ← pow_add, show k % 2 + 2 * (k / 2) = k by omega]

/-- The lower-triangular matrix of `1 : SprugnoliGroup R` matches
`RiordanArray.aeratedAppell 1`. -/
theorem one_toLowerTriangular_eq_aeratedAppell :
    (1 : SprugnoliGroup R).toLowerTriangular =
      RiordanArray.toLowerTriangularHom
        (RiordanArray.aeratedAppell 1 one_mem_orderSet_zero) := by
  rw [toLowerTriangular_one, RiordanArray.aeratedAppell_one, map_one]

/-- Aerated Appell matrix bridge between `SprugnoliGroup.appell (expand 2 h)` and
`RiordanArray.aeratedAppell h`. -/
theorem appell_expand_two_toLowerTriangular_eq (h : R⟦X⟧) (hh : h ∈ orderSet R 0) :
    (appell (expand 2 two_ne_zero h) (expand_two_mem_orderSet_zero_iff.mpr hh)).toLowerTriangular =
      RiordanArray.toLowerTriangularHom (RiordanArray.aeratedAppell h hh) := by
  rw [appell_toLowerTriangular_eq_riordanArray]
  congr 1
  ext1 <;> simp

end SprugnoliGroup

/-- Appell specialization `S(g, X, X) = T(g, X)`. -/
@[simp] theorem sprugnoliArray_X_X (g : R⟦X⟧) : sprugnoliArray g X X = riordanCoeff g X := by
  ext n k; rw [sprugnoliArray_apply, riordanCoeff_eq, mul_assoc, ← sq X, ← pow_mul, ← pow_add,
    show k % 2 + 2 * (k / 2) = k by omega]

/-- Principal `N × N` Appell specialization `S_N(g, X, X) = T_N(g, X)`. -/
@[simp] theorem sprugnoliTrunc_X_X (N : ℕ) (g : R⟦X⟧) :
    sprugnoliTrunc N g X X = riordanTrunc N g X := by
  ext i j
  rw [sprugnoliTrunc_apply, ← sprugnoliArray_apply, sprugnoliArray_X_X, riordanCoeff_eq,
    riordanTrunc_apply]

/-- Bivariate generating function of an Appell-type Sprugnoli array `S(g, X, X)`. -/
theorem bivGenFun_sprugnoliArray_X_X (g : R⟦X⟧) :
    bivGenFun (sprugnoliArray g X X) = bivX g * Ring.inverse (1 - bivY * bivX X) := by
  rw [sprugnoliArray_X_X, bivGenFun_riordanCoeff]

/-- **Odd square-root existence for `X * f₂`**: when `2` is invertible in `R` and `coeff 1 f₂` is a
square in `Rˣ` for `f₂ ∈ oddOrderOneSet R`, there exists `ψ ∈ oddOrderOneSet R` with
`ψ ^ 2 = X * f₂`. -/
theorem exists_oddOrderOneSet_sq_eq_X_mul [Invertible (2 : R)] {f₂ : R⟦X⟧}
    (hf₂ : f₂ ∈ oddOrderOneSet R) (hc : ∃ c : Rˣ, (c : R) ^ 2 = coeff 1 f₂) :
    ∃ ψ ∈ oddOrderOneSet R, ψ ^ 2 = X * f₂ := by
  obtain ⟨c, hc_sq⟩ := hc
  let u : R⟦X⟧ := C ((c⁻¹ : Rˣ) : R) ^ 2 * oddBisect f₂
  have hu0 : constantCoeff u = 1 := by
    rw [map_mul, map_pow, constantCoeff_C, constantCoeff_oddBisect, ← hc_sq, ← mul_pow,
      Units.inv_mul, one_pow]
  have hcs : C (c : R) * posSqrt u ∈ orderSet R 0 := by
    rw [mem_orderSet_zero_iff, map_mul, constantCoeff_C, constantCoeff_posSqrt, mul_one]
    exact c.isUnit
  refine ⟨X * expand 2 two_ne_zero (C (c : R) * posSqrt u),
    X_mul_expand_two_mem_oddOrderOneSet hcs, ?_⟩
  have hcu : C ((c : R) ^ 2) * u = oddBisect f₂ := by
    change C ((c : R) ^ 2) * (C ((c⁻¹ : Rˣ) : R) ^ 2 * oddBisect f₂) = oddBisect f₂
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one, one_mul]
  rw [mul_pow, ← map_pow, mul_pow, posSqrt_sq hu0, ← map_pow, hcu, sq X, mul_assoc,
    ← isOdd_iff_eq_X_mul_expand_two_oddBisect.mp (mem_oddOrderOneSet_iff.mp hf₂).2]

/-- **Odd square-root compositional-inverse bridge**: for `f₂, ψ ∈ oddOrderOneSet R` with
`ψ ^ 2 = X * f₂`, expanding the compositional inverse of `evenBisect (X * f₂)` by `X ↦ X^2`
equals the square of the compositional inverse of `ψ`. -/
theorem expand_two_substInv_evenBisect_eq_sq {f₂ ψ : R⟦X⟧}
    (hf₂ : f₂ ∈ oddOrderOneSet R) (hψ : ψ ∈ oddOrderOneSet R) (hsq : ψ ^ 2 = X * f₂) :
    expand 2 two_ne_zero ((evenBisect (X * f₂)).substInvOfIsUnit
      (oddOrderOneSet_isUnit_coeff_one_evenBisect_X_mul hf₂)) =
      (ψ.substInvOfIsUnit (oddOrderOneSet_isUnit_coeff_one hψ)) ^ 2 := by
  have hU0 := (mem_orderSet_one_iff.mp (oddOrderOneSet_evenBisect_X_mul_mem_orderSet_one hf₂)).1
  have hU1 := oddOrderOneSet_isUnit_coeff_one_evenBisect_X_mul hf₂
  have hw_left :
      (((evenBisect (X * f₂)).substInvOfIsUnit hU1).subst (evenBisect (X * f₂)) : R⟦X⟧) = X :=
    subst_substInvOfIsUnit_left (evenBisect (X * f₂)) hU0 hU1
  have hψ0 := (mem_orderSet_one_iff.mp (mem_oddOrderOneSet_iff.mp hψ).1).1
  have hψ1 := oddOrderOneSet_isUnit_coeff_one hψ
  have hψbar0 : constantCoeff (ψ.substInvOfIsUnit hψ1) = 0 := constantCoeff_substInvOfIsUnit ψ hψ1
  have hψbar_right : (ψ.subst (ψ.substInvOfIsUnit hψ1) : R⟦X⟧) = X :=
    subst_substInvOfIsUnit_right ψ hψ0 hψ1
  have hUX := X_mul_eq_expand_two_evenBisect_X_mul (mem_oddOrderOneSet_iff.mp hf₂).2
  generalize (evenBisect (X * f₂)).substInvOfIsUnit hU1 = w at hw_left ⊢
  generalize ψ.substInvOfIsUnit hψ1 = ψbar at hψbar0 hψbar_right ⊢
  generalize evenBisect (X * f₂) = U at hU0 hw_left hUX
  have hψbar_sq0 : constantCoeff (ψbar ^ 2) = 0 := by rw [map_pow, hψbar0, zero_pow two_ne_zero]
  have hU_ψbar : (U.subst (ψbar ^ 2) : R⟦X⟧) = X ^ 2 := by
    have hsub := congrArg (fun p : R⟦X⟧ ↦ (p.subst ψbar : R⟦X⟧)) (hsq.trans hUX)
    rw [subst_pow (.of_constantCoeff_zero' hψbar0), hψbar_right, ← subst_X_sq_eq_expand_two U,
      subst_subst_of_constantCoeff_eq_zero (by simp) hψbar0 U,
      subst_pow (.of_constantCoeff_zero' hψbar0), X_subst_of_constantCoeff_eq_zero hψbar0] at hsub
    exact hsub.symm
  rw [(subst_X_sq_eq_expand_two w).symm, ← hU_ψbar,
    ← subst_subst_of_constantCoeff_eq_zero hU0 hψbar_sq0 w, hw_left,
    X_subst_of_constantCoeff_eq_zero hψbar_sq0]

namespace SprugnoliGroup

/-- Barry's inverse formula for `A : SprugnoliGroup R` in terms of the compositional inverse
`ψbar` of any odd square root `ψ ∈ oddOrderOneSet R` of `X * A.f₂`. -/
theorem inv_eq_of_sq_eq_X_mul_f₂ (A : SprugnoliGroup R) {ψ : R⟦X⟧}
    (hψ : ψ ∈ oddOrderOneSet R) (hsq : ψ ^ 2 = X * A.f₂) :
    let ψbar := ψ.substInvOfIsUnit (oddOrderOneSet_isUnit_coeff_one hψ)
    ∃ (hf₁ : (X - (evenBisect A.f₁).subst (ψbar ^ 2)) *
          Ring.inverse ((oddBisect A.f₁).subst (ψbar ^ 2)) ∈ orderSet R 1)
      (hf₂ : shiftX (ψbar ^ 2) ∈ oddOrderOneSet R),
      A⁻¹ = ⟨1, (X - (evenBisect A.f₁).subst (ψbar ^ 2)) *
          Ring.inverse ((oddBisect A.f₁).subst (ψbar ^ 2)),
        shiftX (ψbar ^ 2), one_mem_orderSet_zero, hf₁, hf₂⟩ *
        appell (Ring.inverse A.g) (ringInverse_mem_orderSet_zero A.mem_orderSet_zero_g) := by
  intro ψbar
  have heq := expand_two_substInv_evenBisect_eq_sq A.mem_oddOrderOneSet_f₂ hψ hsq
  refine ⟨by rw [← heq]; exact A.invCore.mem_orderSet_one_f₁,
    by rw [← heq]; exact A.invCore.mem_oddOrderOneSet_f₂, ?_⟩
  rw [inv_eq_invCore_mul_appell]; congr 1; ext1
  · rfl
  · simp only [invCore_f₁, heq, ψbar]
  · simp only [invCore_f₂, heq, ψbar]

end SprugnoliGroup
end SprugnoliGroupTheory

/-! ### 5. Concrete Integer and Rational Benchmarks -/

section Benchmarks

/-- Non-Appell involution `(1, -X, X)` in `SprugnoliGroup ℤ`. -/
def sprugnoliSignInvolutionInt : SprugnoliGroup ℤ :=
  ⟨1, -X, X, one_mem_orderSet_zero, by rw [mem_orderSet_one_iff]; simp, X_mem_oddOrderOneSet⟩

/-- `sprugnoliSignInvolutionInt` has order `2` in `SprugnoliGroup ℤ` and is non-Appell. -/
theorem sprugnoliSignInvolutionInt_sq_and_not_appell :
    sprugnoliSignInvolutionInt ^ 2 = 1 ∧ sprugnoliSignInvolutionInt ≠ 1 ∧
      ∀ u : ℤ⟦X⟧ˣ, SprugnoliGroup.unitsToSprugnoliHom u ≠ sprugnoliSignInvolutionInt := by
  refine ⟨?_, fun h ↦ ?_, fun _ hu ↦ ?_⟩
  · rw [sq]; ext1
    · simp [sprugnoliSignInvolutionInt]
    · rw [SprugnoliGroup.mul_f₁]
      have hneg : sprugnoliAct (1 : ℤ⟦X⟧) (-X) X (-X) = X := by
        rw [show (-X : ℤ⟦X⟧) = (-1 : ℤ) • X by simp, ← sprugnoliActLinearMap_apply, map_smul,
          sprugnoliActLinearMap_apply, sprugnoliAct_X]; simp
      simp [sprugnoliSignInvolutionInt, hneg]
    · exact SprugnoliGroup.mul_f₂_of_eq_X rfl rfl
  · simpa [sprugnoliSignInvolutionInt] using congrArg (fun A : SprugnoliGroup ℤ ↦ coeff 1 A.f₁) h
  · simpa [sprugnoliSignInvolutionInt] using congrArg (fun A : SprugnoliGroup ℤ ↦ coeff 1 A.f₁) hu

/-- The Sprugnoli group `SprugnoliGroup ℤ` is non-abelian. -/
theorem exists_mul_ne_comm_sprugnoliGroup_int :
    ∃ A B : SprugnoliGroup ℤ, A * B ≠ B * A := by
  let A : SprugnoliGroup ℤ := sprugnoliSignInvolutionInt
  let B := SprugnoliGroup.appell (1 + X : ℤ⟦X⟧) (by rw [mem_orderSet_zero_iff]; simp)
  refine ⟨A, B, fun hab ↦ ?_⟩
  have hc := congrArg (fun M : SprugnoliGroup ℤ ↦ coeff 1 M.g) hab
  have hAB : (A * B).g = 1 - X := by
    rw [SprugnoliGroup.mul_g, SprugnoliGroup.appell_g, ← sprugnoliActLinearMap_apply, map_add]
    simp [A, sprugnoliSignInvolutionInt, sub_eq_add_neg]
  have hBA : (B * A).g = 1 + X := by simp [B, A, sprugnoliSignInvolutionInt]
  rw [hAB, hBA] at hc; simp [coeff_one_X] at hc

/-- Over `ℚ`, `f₂ = X + 4 * X ^ 3 ∈ oddOrderOneSet ℚ` admits an odd square root of `X * f₂` in
`oddOrderOneSet ℚ`. -/
theorem exists_oddOrderOneSet_sq_eq_X_mul_rat :
    ∃ ψ ∈ oddOrderOneSet ℚ, ψ ^ 2 = X * (X + 4 * X ^ 3 : ℚ⟦X⟧) := by
  have hq : (1 + 4 * X : ℚ⟦X⟧) ∈ orderSet ℚ 0 := by rw [mem_orderSet_zero_iff]; simp
  have heq : X * expand 2 two_ne_zero (1 + 4 * X : ℚ⟦X⟧) = X + 4 * X ^ 3 := by
    rw [map_add, map_one, map_mul, map_ofNat, expand_X]; ring
  exact exists_oddOrderOneSet_sq_eq_X_mul (heq ▸ X_mul_expand_two_mem_oddOrderOneSet hq)
    ⟨1, by simp [coeff_one_X]⟩

end Benchmarks
end PowerSeries
end
