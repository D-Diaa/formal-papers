/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.BinomialTransform.AntiDiagonal
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Recurrence, Nonnegativity, and Row-Stochasticity of Binomial Transforms

Reusable theory of entrywise recurrences, nonnegativity propagation, row-stochasticity criteria,
and the Britnell–Wildon stochastic global anti-diagonal eigenvalue conjecture for finite binomial
transforms `H^λ = B(n) * Diag(λ) * B(n)⁻¹` (`Matrix.binomialTransform`) inside
`namespace PaperLib.Matrix`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.binomialTransformFactor`: division-free scaled matrix `F^λ` satisfying
  `H^λ_{x,y} = (x.choose y) * F^λ_{x,y}`.
* `PaperLib.Matrix.StochasticGlobalAntiDiagConjectureFor`,
  `PaperLib.Matrix.StochasticGlobalAntiDiagConjecture`: open Britnell–Wildon conjecture
  characterizing real row-stochastic matrices with distinct eigenvalues and the global
  anti-diagonal eigenvalue property.

## Main results

* `PaperLib.Matrix.binomialTransform_eq_choose_mul_factor`,
  `PaperLib.Matrix.binomialTransformFactor_recurrence`,
  `PaperLib.Matrix.binomialTransform_subdiag`, `PaperLib.Matrix.binomialTransform_recurrence`:
  Pascal-style difference recurrence, subdiagonal formula, and divided recurrence over
  characteristic-zero fields.
* `PaperLib.Matrix.binomialTransform_nonneg_iff_botRow`,
  `PaperLib.Matrix.binomialTransform_eq_zero_of_eq_zero`,
  `PaperLib.Matrix.binomialTransform_eq_of_eq_succ`: bottom-row characterization of entrywise
  nonnegativity, downward/diagonal zero propagation, and tail constancy of eigenvalues on
  subdiagonal zeros, plus sharpness witnesses
  (`PaperLib.Matrix.exists_binomialTransform_nonneg_eq_zero_ne_zero_drop_le`,
  `PaperLib.Matrix.exists_binomialTransform_nonneg_eq_zero_ne_zero_drop_row_le`,
  `PaperLib.Matrix.exists_binomialTransform_nonneg_eq_zero_ne_zero_drop_col_le`).
* `PaperLib.Matrix.binomialTransform_stochastic_iff`,
  `PaperLib.Matrix.binomialTransform_mul_exchangeMatrix_stochastic_iff`,
  `PaperLib.Matrix.binomialTransform_strictAnti_and_pos_iff_of_strict`,
  `PaperLib.Matrix.exists_binomialTransform_stochastic_strictAnti_finThree`: row-stochasticity
  criteria for `H^λ` and `H^λ * J(n)` over `ℝ`, strict antitonicity of `λ`, and
  sub-anti-diagonal positivity.
* `PaperLib.Matrix.stochasticGlobalAntiDiagConjectureFor_iff_lowerTriangular`,
  `PaperLib.Matrix.stochasticGlobalAntiDiagConjecture_iff_lowerTriangular`,
  `PaperLib.Matrix.stochasticGlobalAntiDiagConjectureFor_zero`,
  `PaperLib.Matrix.stochasticGlobalAntiDiagConjectureFor_one`: equivalence with the
  lower-triangular diagonal-injectivity formulation and unconditional base cases `n = 0, 1`.

## References

* J. R. Britnell and M. Wildon, *Involutive random walks on total orders and the anti-diagonal
  eigenvalue property*, Linear Algebra Appl. **642** (2022), 160–209,
  doi:10.1016/j.laa.2022.01.018.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  doi:10.1137/1.9781611971262.

## Tags

binomial transform, Pascal matrix, row-stochastic matrix, anti-diagonal eigenvalue property
-/

public section

open scoped BigOperators Matrix Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Division-free factor matrix and Pascal-style recurrence -/

section RingRecurrence

/-- Division-free scaled matrix `F^λ` satisfying `H^λ_{x,y} = (x.choose y) * F^λ_{x,y}`. -/
def binomialTransformFactor (n : ℕ) {R : Type*} [CommRing R] (lam : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  _root_.Matrix.of fun x y ↦ if y.1 ≤ x.1 then
    ∑ e ∈ Finset.range (x.1 - y.1 + 1), (-1 : R) ^ e * ((x.1 - y.1).choose e : R) *
      (if h : y.1 + e < n then lam ⟨y.1 + e, h⟩ else 0)
    else 0

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Entrywise evaluation of `PaperLib.Matrix.binomialTransformFactor`. -/
theorem binomialTransformFactor_apply (lam : Fin n → R) (x y : Fin n) :
    binomialTransformFactor n lam x y = if y.1 ≤ x.1 then
      ∑ e ∈ Finset.range (x.1 - y.1 + 1), (-1 : R) ^ e * ((x.1 - y.1).choose e : R) *
        (if h : y.1 + e < n then lam ⟨y.1 + e, h⟩ else 0)
      else 0 := by rfl

/-- Diagonal entries of `PaperLib.Matrix.binomialTransformFactor n lam` equal `lam x`. -/
@[simp] theorem binomialTransformFactor_diag (lam : Fin n → R) (x : Fin n) :
    binomialTransformFactor n lam x x = lam x := by
  rw [binomialTransformFactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    Nat.sub_self, zero_add, Finset.sum_range_one]
  simp [x.2]

/-- Strictly upper-triangular entries (`x.1 < y.1`) of
`PaperLib.Matrix.binomialTransformFactor n lam` vanish. -/
@[simp] theorem binomialTransformFactor_of_lt (lam : Fin n → R) {x y : Fin n} (hxy : x.1 < y.1) :
    binomialTransformFactor n lam x y = 0 := by
  rw [binomialTransformFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hxy))]

/-- Factorization `H^λ_{x,y} = (x.1.choose y.1 : R) * F^λ_{x,y}` valid for all `x, y : Fin n`. -/
theorem binomialTransform_eq_choose_mul_factor (lam : Fin n → R) (x y : Fin n) :
    binomialTransform n lam x y = (x.1.choose y.1 : R) * binomialTransformFactor n lam x y := by
  by_cases hyx : y.1 ≤ x.1
  · rw [binomialTransform_apply_of_le lam hyx, binomialTransformFactor_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd hyx h)]
  · have hlt : OrderDual.toDual y < OrderDual.toDual x :=
      OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (Nat.lt_of_not_ge hyx))
    rw [binomialTransform_isLowerTriangular lam hlt, binomialTransformFactor_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hyx), mul_zero]

/-- Division-free recurrence `F^λ_{x+1, y} = F^λ_{x, y} - F^λ_{x+1, y+1}` for `y ≤ x < n - 1`. -/
theorem binomialTransformFactor_recurrence (lam : Fin n → R) {x y : Fin n} (hx : x.1 + 1 < n)
    (hyx : y.1 ≤ x.1) :
    binomialTransformFactor n lam ⟨x.1 + 1, hx⟩ y =
      binomialTransformFactor n lam x y -
        binomialTransformFactor n lam ⟨x.1 + 1, hx⟩ ⟨y.1 + 1, by omega⟩ := by
  simp only [binomialTransformFactor_apply, show y.1 ≤ x.1 + 1 by omega, hyx,
    show y.1 + 1 ≤ x.1 + 1 by omega, ↓reduceIte]
  set k := x.1 - y.1
  rw [show x.1 + 1 - y.1 = k + 1 by omega, show x.1 + 1 - (y.1 + 1) = k by omega]
  let f : ℕ → R := fun j ↦ if h : y.1 + j < n then lam ⟨y.1 + j, h⟩ else 0
  have hshift : (∑ e ∈ Finset.range (k + 1), (-1 : R) ^ e * (k.choose e : R) *
      (if h : y.1 + 1 + e < n then lam ⟨y.1 + 1 + e, h⟩ else 0)) =
      ∑ e ∈ Finset.range (k + 1), (-1 : R) ^ e * (k.choose e : R) * f (e + 1) :=
    Finset.sum_congr rfl fun e _ ↦ by
      dsimp [f]; congr 1
      by_cases h : y.1 + 1 + e < n
      · have h' : y.1 + (e + 1) < n := by omega
        simp only [h, h', ↓reduceDIte]; exact congrArg lam (Fin.ext (by dsimp; omega))
      · have h' : ¬ y.1 + (e + 1) < n := by omega
        simp only [h, h', ↓reduceDIte]
  rw [hshift]
  have hL : (∑ e ∈ Finset.range (k + 1 + 1), (-1 : R) ^ e * ((k + 1).choose e : R) * f e) =
      f 0 +
        (∑ e ∈ Finset.range k, (-1 : R) ^ (e + 1) * ((k + 1).choose (e + 1) : R) * f (e + 1)) +
        (-1 : R) ^ (k + 1) * f (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Finset.sum_range_succ']
    simp [Nat.choose_zero_right]; ring
  have hR1 : (∑ e ∈ Finset.range (k + 1), (-1 : R) ^ e * (k.choose e : R) * f e) =
      f 0 + ∑ e ∈ Finset.range k, (-1 : R) ^ (e + 1) * (k.choose (e + 1) : R) * f (e + 1) := by
    rw [Finset.sum_range_succ']; simp [Nat.choose_zero_right, add_comm]
  have hR2 : (∑ e ∈ Finset.range (k + 1), (-1 : R) ^ e * (k.choose e : R) * f (e + 1)) =
      (∑ e ∈ Finset.range k, (-1 : R) ^ e * (k.choose e : R) * f (e + 1)) +
        (-1 : R) ^ k * f (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  change (∑ e ∈ Finset.range (k + 1 + 1), (-1 : R) ^ e * ((k + 1).choose e : R) * f e) = _
  rw [hL, hR1, hR2]
  have hmid : (∑ e ∈ Finset.range k, (-1 : R) ^ (e + 1) * ((k + 1).choose (e + 1) : R) *
      f (e + 1)) =
      (∑ e ∈ Finset.range k, (-1 : R) ^ (e + 1) * (k.choose (e + 1) : R) * f (e + 1)) -
        ∑ e ∈ Finset.range k, (-1 : R) ^ e * (k.choose e : R) * f (e + 1) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring
  rw [hmid, pow_succ]; ring

/-- Subdiagonal entry formula `H^λ_{x+1, x} = (x + 1) * (λ_x - λ_{x+1})`. -/
theorem binomialTransform_subdiag (lam : Fin n → R) {x : ℕ} (hx : x + 1 < n) :
    binomialTransform n lam ⟨x + 1, hx⟩ ⟨x, by omega⟩ =
      ((x + 1 : ℕ) : R) * (lam ⟨x, by omega⟩ - lam ⟨x + 1, hx⟩) := by
  rw [binomialTransform_apply_of_le lam (by dsimp; omega)]
  have hchoose : (x + 1).choose x = x + 1 := by
    rw [← Nat.choose_symm (Nat.le_succ x), show x.succ - x = 1 by omega, Nat.choose_one_right]
  rw [hchoose, show x + 1 - x + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
  simp [show x < n by omega, hx]; ring

end RingRecurrence

/-- Divided entry recurrence for `Matrix.binomialTransform` over a characteristic-zero field. -/
theorem binomialTransform_recurrence {n : ℕ} {F : Type*} [Field F] [CharZero F]
    (lam : Fin n → F) {x y : Fin n} (hx : x.1 + 1 < n) (hyx : y.1 ≤ x.1) :
    binomialTransform n lam ⟨x.1 + 1, hx⟩ y / (((x.1 + 1).choose y.1 : ℕ) : F) =
      binomialTransform n lam x y / ((x.1.choose y.1 : ℕ) : F) -
        binomialTransform n lam ⟨x.1 + 1, hx⟩ ⟨y.1 + 1, by omega⟩ /
          (((x.1 + 1).choose (y.1 + 1) : ℕ) : F) := by
  have hc1 : (((x.1 + 1).choose y.1 : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : ((x.1.choose y.1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hyx).ne'
  have hc3 : (((x.1 + 1).choose (y.1 + 1) : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [binomialTransform_eq_choose_mul_factor, binomialTransform_eq_choose_mul_factor,
    binomialTransform_eq_choose_mul_factor, mul_div_cancel_left₀ _ hc1,
    mul_div_cancel_left₀ _ hc2, mul_div_cancel_left₀ _ hc3]
  exact binomialTransformFactor_recurrence lam hx hyx

/-! ### 2. Entrywise nonnegativity and zero propagation -/

section NonNegative

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma choose_cast_pos {a b : ℕ} (hba : b ≤ a) : (0 : R) < (a.choose b : R) := by
  exact_mod_cast Nat.choose_pos hba

private lemma binomialTransform_nonneg_iff_factor (lam : Fin n → R) :
    (∀ x y : Fin n, 0 ≤ binomialTransform n lam x y) ↔
      ∀ x y : Fin n, 0 ≤ binomialTransformFactor n lam x y := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · constructor <;> intro _ x y <;> exact (Subsingleton.elim (0 : R) _).le
  · refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
    · by_cases hyx : y.1 ≤ x.1
      · have hx := h x y; rw [binomialTransform_eq_choose_mul_factor] at hx
        exact nonneg_of_mul_nonneg_right hx (choose_cast_pos hyx)
      · rw [binomialTransformFactor_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hyx)]
    · rw [binomialTransform_eq_choose_mul_factor]; exact mul_nonneg (Nat.cast_nonneg _) (h x y)

private lemma factor_nonneg_of_botRow [NeZero n] (lam : Fin n → R)
    (hbot : ∀ y : Fin n, 0 ≤ binomialTransformFactor n lam
      ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ y) :
    ∀ k : ℕ, ∀ x y : Fin n, n - 1 - x.1 = k → 0 ≤ binomialTransformFactor n lam x y := by
  intro k
  induction k with
  | zero =>
    intro x y hx
    have hxn : x = ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ := Fin.ext (by
      have := x.2; dsimp; omega)
    simpa [hxn] using hbot y
  | succ k ih =>
    intro x y hx
    by_cases hyx : y.1 ≤ x.1
    · have hx1 : x.1 + 1 < n := by have := x.2; omega
      have hrec := binomialTransformFactor_recurrence lam hx1 hyx
      have ih1 := ih ⟨x.1 + 1, hx1⟩ y (by dsimp; omega)
      have ih2 := ih ⟨x.1 + 1, hx1⟩ ⟨y.1 + 1, by omega⟩ (by dsimp; omega)
      linarith
    · rw [binomialTransformFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hyx)]

/-- `H^λ` is entrywise nonnegative iff its bottom row `n - 1` is nonnegative. -/
theorem binomialTransform_nonneg_iff_botRow [NeZero n] (lam : Fin n → R) :
    (∀ x y : Fin n, 0 ≤ binomialTransform n lam x y) ↔
      ∀ y : Fin n, 0 ≤ binomialTransform n lam ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ y := by
  refine ⟨fun h y ↦ h _ y, fun hbot ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with hsub | _
  · intro x y; exact (Subsingleton.elim (0 : R) _).le
  · rw [binomialTransform_nonneg_iff_factor]
    have hbotF : ∀ y : Fin n, 0 ≤ binomialTransformFactor n lam
        ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ y := fun y ↦ by
      have hy := hbot y; rw [binomialTransform_eq_choose_mul_factor] at hy
      exact nonneg_of_mul_nonneg_right hy (choose_cast_pos (by have := y.2; dsimp; omega))
    exact fun x y ↦ factor_nonneg_of_botRow lam hbotF (n - 1 - x.1) x y rfl

private lemma factor_eq_zero_of_eq_zero (lam : Fin n → R)
    (hnn : ∀ a b : Fin n, 0 ≤ binomialTransformFactor n lam a b)
    {x y : Fin n} (hyx : y.1 ≤ x.1) (h0 : binomialTransformFactor n lam x y = 0) :
    ∀ k : ℕ, ∀ x' y' : Fin n, x'.1 - x.1 = k → x.1 ≤ x'.1 → y.1 ≤ y'.1 →
      y'.1 - y.1 ≤ x'.1 - x.1 → binomialTransformFactor n lam x' y' = 0 := by
  intro k
  induction k with
  | zero =>
    intro x' y' hkx hxx' hyy' hdiff
    rw [show x' = x from Fin.ext (by omega), show y' = y from Fin.ext (by omega), h0]
  | succ k ih =>
    intro x' y' hkx hxx' hyy' hdiff
    have hxm : x'.1 - 1 < n := by have := x'.2; omega
    have hsucc : x'.1 - 1 + 1 < n := by have := x'.2; omega
    by_cases hcase : y'.1 - y.1 ≤ (x'.1 - 1) - x.1
    · have hrec := binomialTransformFactor_recurrence lam (x := ⟨x'.1 - 1, hxm⟩) (y := y')
        hsucc (by dsimp; omega)
      have ih1 := ih ⟨x'.1 - 1, hxm⟩ y' (by dsimp; omega) (by dsimp; omega) hyy' hcase
      have hge1 := hnn ⟨x'.1 - 1 + 1, hsucc⟩ y'
      have hge2 := hnn ⟨x'.1 - 1 + 1, hsucc⟩ ⟨y'.1 + 1, by omega⟩
      have heq : binomialTransformFactor n lam ⟨x'.1 - 1 + 1, hsucc⟩ y' = 0 := by linarith
      simpa [show (⟨x'.1 - 1 + 1, hsucc⟩ : Fin n) = x' from Fin.ext (by dsimp; omega)] using heq
    · have hym : y'.1 - 1 < n := by have := y'.2; omega
      have hrec := binomialTransformFactor_recurrence lam (x := ⟨x'.1 - 1, hxm⟩)
        (y := ⟨y'.1 - 1, hym⟩) hsucc (by dsimp; omega)
      have ih1 := ih ⟨x'.1 - 1, hxm⟩ ⟨y'.1 - 1, hym⟩ (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega)
      have hge1 := hnn ⟨x'.1 - 1 + 1, hsucc⟩ ⟨y'.1 - 1, hym⟩
      have hge2 := hnn ⟨x'.1 - 1 + 1, hsucc⟩ ⟨y'.1 - 1 + 1, by omega⟩
      have heq : binomialTransformFactor n lam ⟨x'.1 - 1 + 1, hsucc⟩
          ⟨y'.1 - 1 + 1, by omega⟩ = 0 := by linarith
      simpa [show (⟨x'.1 - 1 + 1, hsucc⟩ : Fin n) = x' from Fin.ext (by dsimp; omega),
        show (⟨y'.1 - 1 + 1, by omega⟩ : Fin n) = y' from Fin.ext (by dsimp; omega)] using heq

/-- Zero propagation in an entrywise nonnegative binomial transform for `y ≤ x ≤ x'`, `y ≤ y'`,
and `y' - y ≤ x' - x`. -/
theorem binomialTransform_eq_zero_of_eq_zero (lam : Fin n → R)
    (hnn : ∀ a b : Fin n, 0 ≤ binomialTransform n lam a b) {x y x' y' : Fin n}
    (hyx : y.1 ≤ x.1) (hxx' : x.1 ≤ x'.1) (hyy' : y.1 ≤ y'.1) (hdiff : y'.1 - y.1 ≤ x'.1 - x.1)
    (h0 : binomialTransform n lam x y = 0) :
    binomialTransform n lam x' y' = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  · have hnnF := (binomialTransform_nonneg_iff_factor lam).mp hnn
    rw [binomialTransform_eq_choose_mul_factor] at h0
    have h0F : binomialTransformFactor n lam x y = 0 :=
      (mul_eq_zero.mp h0).resolve_left (choose_cast_pos hyx).ne'
    have hF' := factor_eq_zero_of_eq_zero lam hnnF hyx h0F (x'.1 - x.1) x' y' rfl hxx' hyy' hdiff
    rw [binomialTransform_eq_choose_mul_factor, hF', mul_zero]

/-- If `H^λ` is entrywise nonnegative and `λ_t = λ_{t+1}`, then `λ_k = λ_t` for all `k ≥ t`. -/
theorem binomialTransform_eq_of_eq_succ (lam : Fin n → R)
    (hnn : ∀ a b : Fin n, 0 ≤ binomialTransform n lam a b) {t : ℕ} (ht : t + 1 < n)
    (heq : lam ⟨t, by omega⟩ = lam ⟨t + 1, ht⟩) :
    ∀ k : Fin n, t ≤ k.1 → lam k = lam ⟨t, by omega⟩ := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · intro k _; exact Subsingleton.elim _ _
  · have hsub0 : binomialTransform n lam ⟨t + 1, ht⟩ ⟨t, by omega⟩ = 0 := by
      rw [binomialTransform_subdiag lam ht, heq, sub_self, mul_zero]
    have hstep : ∀ m : ℕ, t ≤ m → ∀ hm : m < n, lam ⟨m, hm⟩ = lam ⟨t, by omega⟩ := by
      intro m htm
      induction m with
      | zero =>
        intro hm
        have ht0 : t = 0 := by omega
        exact congrArg lam (Fin.ext ht0.symm)
      | succ m ih =>
        intro hm
        rcases eq_or_lt_of_le htm with rfl | hlt
        · rfl
        · have hm_lt : m < n := by omega
          have hsub_m := binomialTransform_eq_zero_of_eq_zero lam hnn (x := ⟨t + 1, ht⟩)
            (y := ⟨t, by omega⟩) (x' := ⟨m + 1, hm⟩) (y' := ⟨m, hm_lt⟩) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hsub0
          rw [binomialTransform_subdiag lam hm] at hsub_m
          have hpos : (0 : R) < ((m + 1 : ℕ) : R) := by exact_mod_cast Nat.succ_pos m
          have hdiff : lam ⟨m, hm_lt⟩ - lam ⟨m + 1, hm⟩ = 0 := by
            rcases lt_trichotomy (lam ⟨m, hm_lt⟩ - lam ⟨m + 1, hm⟩) 0 with h1 | h2 | h3
            · exact absurd hsub_m (mul_neg_of_pos_of_neg hpos h1).ne
            · exact h2
            · exact absurd hsub_m (mul_pos hpos h3).ne'
          rw [← ih (by omega) hm_lt]; exact (sub_eq_zero.mp hdiff).symm
    intro k htk; exact hstep k.1 htk k.2

/-- Sharpness witness for `hyx : y.1 ≤ x.1` in
`PaperLib.Matrix.binomialTransform_eq_zero_of_eq_zero`: `H^λ ≥ 0`, `x ≤ x'`, `y ≤ y'`,
`(y'.1 : ℤ) - y.1 ≤ (x'.1 : ℤ) - x.1`, and `H^λ x y = 0` do not imply `H^λ x' y' = 0` when
`x < y` (`H^λ x y = 0` trivially above the diagonal). -/
theorem exists_binomialTransform_nonneg_eq_zero_ne_zero_drop_le :
    ∃ (n : ℕ) (lam : Fin n → ℝ) (x y x' y' : Fin n),
      (∀ a b, 0 ≤ binomialTransform n lam a b) ∧ x.1 ≤ x'.1 ∧ y.1 ≤ y'.1 ∧
      (y'.1 : ℤ) - y.1 ≤ (x'.1 : ℤ) - x.1 ∧ y'.1 - y.1 ≤ x'.1 - x.1 ∧
      binomialTransform n lam x y = 0 ∧ binomialTransform n lam x' y' ≠ 0 := by
  refine ⟨2, fun _ ↦ 1, 0, 1, 1, 1, ?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [binomialTransform_apply, Fin.sum_univ_two]
  · simp [binomialTransform_apply, Fin.sum_univ_two]
  · rw [binomialTransform_diag]; exact one_ne_zero

/-- Sharpness witness for `hxx' : x.1 ≤ x'.1` in
`PaperLib.Matrix.binomialTransform_eq_zero_of_eq_zero` under truncated `ℕ` subtraction: `H^λ ≥ 0`,
`y ≤ x`, `y ≤ y'`, `y'.1 - y.1 ≤ x'.1 - x.1`, and `H^λ x y = 0` do not imply `H^λ x' y' = 0`. -/
theorem exists_binomialTransform_nonneg_eq_zero_ne_zero_drop_row_le :
    ∃ (n : ℕ) (lam : Fin n → ℝ) (x y x' y' : Fin n),
      (∀ a b, 0 ≤ binomialTransform n lam a b) ∧ y.1 ≤ x.1 ∧ y.1 ≤ y'.1 ∧
      y'.1 - y.1 ≤ x'.1 - x.1 ∧
      binomialTransform n lam x y = 0 ∧ binomialTransform n lam x' y' ≠ 0 := by
  let lam : Fin 3 → ℝ := fun i ↦ (2 - (i.1 : ℝ))
  refine ⟨3, lam, 2, 0, 0, 0, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [binomialTransform_apply, Fin.sum_univ_three, lam]
  · norm_num [binomialTransform_apply, Fin.sum_univ_three, lam]
  · rw [binomialTransform_diag]; norm_num [lam]

/-- Sharpness witness for `hyy' : y.1 ≤ y'.1` in
`PaperLib.Matrix.binomialTransform_eq_zero_of_eq_zero`: `H^λ ≥ 0`, `y ≤ x`, `x ≤ x'`,
`(y'.1 : ℤ) - y.1 ≤ (x'.1 : ℤ) - x.1`, and `H^λ x y = 0` do not imply `H^λ x' y' = 0` when
`y' < y`. -/
theorem exists_binomialTransform_nonneg_eq_zero_ne_zero_drop_col_le :
    ∃ (n : ℕ) (lam : Fin n → ℝ) (x y x' y' : Fin n),
      (∀ a b, 0 ≤ binomialTransform n lam a b) ∧ y.1 ≤ x.1 ∧ x.1 ≤ x'.1 ∧
      (y'.1 : ℤ) - y.1 ≤ (x'.1 : ℤ) - x.1 ∧ y'.1 - y.1 ≤ x'.1 - x.1 ∧
      binomialTransform n lam x y = 0 ∧ binomialTransform n lam x' y' ≠ 0 := by
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨2, lam, 1, 1, 1, 0, ?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> norm_num [binomialTransform_apply, Fin.sum_univ_two, lam]
  · rw [binomialTransform_diag]; simp [lam]
  · norm_num [binomialTransform_apply, Fin.sum_univ_two, lam]

end NonNegative

/-! ### 3. Row-stochasticity and the stochastic global ADEP conjecture -/

section Stochastic

private lemma binomialTransform_botRow_rev_eq {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (z : Fin n) :
    binomialTransform n lam ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ z.rev =
      ((n - 1).choose z.rev.1 : ℝ) * ∑ e ∈ Finset.range (z.1 + 1), (-1 : ℝ) ^ e *
        (z.1.choose e : ℝ) * (if h : z.rev.1 + e < n then lam ⟨z.rev.1 + e, h⟩ else 0) := by
  have hz := z.2
  rw [binomialTransform_apply_of_le lam (by dsimp; omega),
    show (⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ : Fin n).1 - z.rev.1 = z.1 by dsimp; omega]

private lemma binomialTransform_row_sum {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (x : Fin n) :
    ∑ y : Fin n, binomialTransform n lam x y = lam 0 := by
  calc ∑ y : Fin n, binomialTransform n lam x y
      = (binomialTransform n lam *ᵥ binomialCol n ℝ 0) x := by
          simp [_root_.Matrix.mulVec, dotProduct]
    _ = lam 0 := by
        have h := binomialTransform_mulVec_binomialCol lam 0
        simp only [Fin.val_zero] at h
        rw [h]; simp

private lemma binomialTransform_mul_exchangeMatrix_row_sum {n : ℕ} [NeZero n] (lam : Fin n → ℝ)
    (x : Fin n) :
    ∑ z : Fin n, (binomialTransform n lam * exchangeMatrix n ℝ) x z = lam 0 := by
  calc ∑ z : Fin n, (binomialTransform n lam * exchangeMatrix n ℝ) x z
      = ∑ z : Fin n, binomialTransform n lam x (Fin.revPerm z) :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [mul_exchangeMatrix, _root_.Matrix.submatrix_apply, id_eq]; rfl
    _ = ∑ y : Fin n, binomialTransform n lam x y :=
        Equiv.sum_comp Fin.revPerm (binomialTransform n lam x)
    _ = lam 0 := binomialTransform_row_sum lam x

/-- Characterization of row-stochasticity of `H^λ * J(n)` over `ℝ`. -/
theorem binomialTransform_mul_exchangeMatrix_stochastic_iff {n : ℕ} [NeZero n]
    (lam : Fin n → ℝ) :
    binomialTransform n lam * exchangeMatrix n ℝ ∈ _root_.Matrix.rowStochastic ℝ (Fin n) ↔
      lam 0 = 1 ∧ ∀ z : Fin n, 0 ≤ ∑ e ∈ Finset.range (z.1 + 1), (-1 : ℝ) ^ e *
        (z.1.choose e : ℝ) * (if h : z.rev.1 + e < n then lam ⟨z.rev.1 + e, h⟩ else 0) := by
  rw [_root_.Matrix.mem_rowStochastic_iff_sum]
  constructor
  · rintro ⟨hnn, hsum⟩
    refine ⟨?_, fun z ↦ ?_⟩
    · have h0 := hsum 0; rwa [binomialTransform_mul_exchangeMatrix_row_sum] at h0
    · have hbot := hnn ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ z
      rw [mul_exchangeMatrix, _root_.Matrix.submatrix_apply, id_eq,
        binomialTransform_botRow_rev_eq] at hbot
      have hpos : (0 : ℝ) < ((n - 1).choose z.rev.1 : ℝ) := by
        have := z.2; exact_mod_cast Nat.choose_pos (by rw [Fin.val_rev]; omega)
      exact nonneg_of_mul_nonneg_right hbot hpos
  · rintro ⟨h0, hsums⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · have hbot : ∀ y : Fin n, 0 ≤ binomialTransform n lam
          ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ y := fun y ↦ by
        rw [← Fin.rev_rev y, binomialTransform_botRow_rev_eq]
        exact mul_nonneg (Nat.cast_nonneg _) (hsums y.rev)
      have hnnH := (binomialTransform_nonneg_iff_botRow lam).mpr hbot
      intro x z; rw [mul_exchangeMatrix, _root_.Matrix.submatrix_apply, id_eq]; exact hnnH x z.rev
    · rw [binomialTransform_mul_exchangeMatrix_row_sum, h0]

/-- Characterization of row-stochasticity of `H^λ` over `ℝ`. -/
theorem binomialTransform_stochastic_iff {n : ℕ} [NeZero n] (lam : Fin n → ℝ) :
    binomialTransform n lam ∈ _root_.Matrix.rowStochastic ℝ (Fin n) ↔
      lam 0 = 1 ∧ ∀ z : Fin n, 0 ≤ ∑ e ∈ Finset.range (z.1 + 1), (-1 : ℝ) ^ e *
        (z.1.choose e : ℝ) * (if h : z.rev.1 + e < n then lam ⟨z.rev.1 + e, h⟩ else 0) := by
  rw [← binomialTransform_mul_exchangeMatrix_stochastic_iff,
    _root_.Matrix.mem_rowStochastic_iff_sum, _root_.Matrix.mem_rowStochastic_iff_sum]
  refine and_congr ?_ (forall_congr' fun x ↦ ?_)
  · constructor <;> intro h x y
    · rw [mul_exchangeMatrix, _root_.Matrix.submatrix_apply, id_eq]; exact h x y.rev
    · have hy := h x y.rev
      rwa [mul_exchangeMatrix, _root_.Matrix.submatrix_apply, id_eq, Fin.rev_rev] at hy
  · rw [binomialTransform_row_sum, binomialTransform_mul_exchangeMatrix_row_sum]

/-- Strict positivity of the bottom-row alternating sums implies `StrictAnti lam` and strict
positivity of `(H^λ * J(n)) x z` precisely on `n - 1 ≤ x.1 + z.1`. -/
theorem binomialTransform_strictAnti_and_pos_iff_of_strict {n : ℕ} [NeZero n] (lam : Fin n → ℝ)
    (hstrict : ∀ z : Fin n, 0 < ∑ e ∈ Finset.range (z.1 + 1), (-1 : ℝ) ^ e *
      (z.1.choose e : ℝ) * (if h : z.rev.1 + e < n then lam ⟨z.rev.1 + e, h⟩ else 0)) :
    StrictAnti lam ∧ ∀ x z : Fin n,
      0 < (binomialTransform n lam * exchangeMatrix n ℝ) x z ↔ n - 1 ≤ x.1 + z.1 := by
  have hbot_pos : ∀ y : Fin n,
      0 < binomialTransform n lam ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ y := fun y ↦ by
    rw [← Fin.rev_rev y, binomialTransform_botRow_rev_eq]
    have hpos : (0 : ℝ) < ((n - 1).choose y.rev.rev.1 : ℝ) := by
      have := y.2; exact_mod_cast Nat.choose_pos (by dsimp; omega)
    exact mul_pos hpos (hstrict y.rev)
  have hnn : ∀ x y : Fin n, 0 ≤ binomialTransform n lam x y :=
    (binomialTransform_nonneg_iff_botRow lam).mpr fun y ↦ (hbot_pos y).le
  have hH_pos : ∀ x y : Fin n, y.1 ≤ x.1 → 0 < binomialTransform n lam x y := by
    intro x y hyx
    by_contra hle
    have h0 : binomialTransform n lam x y = 0 := le_antisymm (not_lt.mp hle) (hnn x y)
    let y' : Fin n := ⟨(n - 1) - (x.1 - y.1), by have := x.2; omega⟩
    have hbot0 : binomialTransform n lam ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ y' = 0 :=
      binomialTransform_eq_zero_of_eq_zero lam hnn hyx (by dsimp; have := x.2; omega)
        (by dsimp [y']; have := x.2; omega) (by dsimp [y']; have := x.2; omega) h0
    exact (hbot_pos y').ne' hbot0
  refine ⟨?_, fun x z ↦ ?_⟩
  · have hsucc : ∀ k : ℕ, (hk : k + 1 < n) → lam ⟨k + 1, hk⟩ < lam ⟨k, by omega⟩ := fun k hk ↦ by
      have hlt := hH_pos ⟨k + 1, hk⟩ ⟨k, by omega⟩ (by dsimp; omega)
      rw [binomialTransform_subdiag lam hk] at hlt
      have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact sub_pos.mp (pos_of_mul_pos_right hlt hkpos.le)
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ x y : Fin n, x.1 + d = y.1 → 0 < d → lam y < lam x := by
      intro d
      induction d with
      | zero => intro _ _ _ h0; omega
      | succ d ih =>
        intro x y hxy _; have hy2 := y.2
        rcases eq_or_ne d 0 with rfl | hd
        · have hy : y = ⟨x.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hy]; exact hsucc x.1 (by omega)
        · have hx1 : x.1 + 1 < n := by omega
          exact lt_trans (ih ⟨x.1 + 1, hx1⟩ y (by dsimp; omega) (Nat.pos_of_ne_zero hd))
            (hsucc x.1 hx1)
    exact hstep (b.1 - a.1) a b (Nat.add_sub_cancel' (Fin.lt_def.mp hab).le)
      (by have := Fin.lt_def.mp hab; omega)
  · rw [mul_exchangeMatrix, _root_.Matrix.submatrix_apply, id_eq]
    constructor
    · intro hpos; by_contra hlt; have := z.2
      have h0 : binomialTransform n lam x z.rev = 0 := binomialTransform_isLowerTriangular lam
        (OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (by rw [Fin.val_rev]; omega)))
      exact (lt_irrefl (0 : ℝ)) (h0 ▸ hpos)
    · intro hsum; have := z.2; exact hH_pos x z.rev (by rw [Fin.val_rev]; omega)

/-- Concrete `Fin 3` joint witness (`lam i = (1 / 2 : ℝ) ^ i.1`): `H^λ * J(3)` is row-stochastic
with strictly antitone eigenvalues, strictly positive entries on `2 ≤ x + z`, and `H^λ` satisfies
the global anti-diagonal eigenvalue property. -/
theorem exists_binomialTransform_stochastic_strictAnti_finThree :
    ∃ lam : Fin 3 → ℝ,
      binomialTransform 3 lam * exchangeMatrix 3 ℝ ∈ _root_.Matrix.rowStochastic ℝ (Fin 3) ∧
      StrictAnti lam ∧
      (binomialTransform 3 lam).IsGlobalAntiDiagEigenvalue ∧
      (∀ x z : Fin 3,
        0 < (binomialTransform 3 lam * exchangeMatrix 3 ℝ) x z ↔ 2 ≤ x.1 + z.1) := by
  let lam : Fin 3 → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i.1
  have hstrict : ∀ z : Fin 3, 0 < ∑ e ∈ Finset.range (z.1 + 1), (-1 : ℝ) ^ e *
      (z.1.choose e : ℝ) * (if h : z.rev.1 + e < 3 then lam ⟨z.rev.1 + e, h⟩ else 0) := by
    intro z; fin_cases z <;> norm_num [Finset.sum_range_succ, Fin.rev, lam]
  have hstoch :
      binomialTransform 3 lam * exchangeMatrix 3 ℝ ∈ _root_.Matrix.rowStochastic ℝ (Fin 3) :=
    (binomialTransform_mul_exchangeMatrix_stochastic_iff lam).mpr
      ⟨by norm_num [lam], fun z ↦ (hstrict z).le⟩
  obtain ⟨hanti, hpos⟩ := binomialTransform_strictAnti_and_pos_iff_of_strict lam hstrict
  exact ⟨lam, hstoch, hanti, isGlobalAntiDiagEigenvalue_binomialTransform lam, hpos⟩

/-- **Stochastic Global Anti-Diagonal Eigenvalue Conjecture** at order `n : ℕ` (John R. Britnell
and Mark Wildon, *Involutive random walks on total orders and the anti-diagonal eigenvalue
property*, Linear Algebra Appl. **642** (2022), 160–209, Conjecture 2.7): an `n × n` real
row-stochastic matrix with distinct eigenvalues (`L.charpoly.Separable`) satisfies the global
anti-diagonal eigenvalue property if and only if `L` is a binomial transform `H^λ`. -/
def StochasticGlobalAntiDiagConjectureFor (n : ℕ) : Prop :=
  ∀ L : Matrix (Fin n) (Fin n) ℝ,
    L ∈ _root_.Matrix.rowStochastic ℝ (Fin n) →
    L.charpoly.Separable →
    (L.IsGlobalAntiDiagEigenvalue ↔ ∃ lam : Fin n → ℝ, L = binomialTransform n lam)

/-- Equivalence characterization for `PaperLib.Matrix.StochasticGlobalAntiDiagConjectureFor`. -/
theorem stochasticGlobalAntiDiagConjectureFor_iff (n : ℕ) :
    StochasticGlobalAntiDiagConjectureFor n ↔
      ∀ L : Matrix (Fin n) (Fin n) ℝ,
        L ∈ _root_.Matrix.rowStochastic ℝ (Fin n) →
        L.charpoly.Separable →
        (L.IsGlobalAntiDiagEigenvalue ↔ ∃ lam : Fin n → ℝ, L = binomialTransform n lam) := by rfl

/-- **Stochastic Global Anti-Diagonal Eigenvalue Conjecture** across all finite orders `n : ℕ`
(John R. Britnell and Mark Wildon, *Linear Algebra Appl.* **642** (2022), Conjecture 2.7). -/
def StochasticGlobalAntiDiagConjecture : Prop :=
  ∀ n : ℕ, StochasticGlobalAntiDiagConjectureFor n

/-- Equivalence characterization for `PaperLib.Matrix.StochasticGlobalAntiDiagConjecture`. -/
theorem stochasticGlobalAntiDiagConjecture_iff :
    StochasticGlobalAntiDiagConjecture ↔
      ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ),
        L ∈ _root_.Matrix.rowStochastic ℝ (Fin n) →
        L.charpoly.Separable →
        (L.IsGlobalAntiDiagEigenvalue ↔ ∃ lam : Fin n → ℝ, L = binomialTransform n lam) := by rfl

private lemma charpoly_of_isLowerTriangular {n : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin n) (Fin n) R} (hLT : L.IsLowerTriangular) :
    L.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (L i i)) := by
  have hUT : Lᵀ.IsUpperTriangular := fun i j hij ↦ hLT hij
  rw [← _root_.Matrix.charpoly_transpose, _root_.Matrix.charpoly_of_isUpperTriangular Lᵀ hUT]
  rfl

/-- Equivalence of `PaperLib.Matrix.StochasticGlobalAntiDiagConjectureFor n` with the
lower-triangular formulation using pairwise distinct diagonal entries `Function.Injective L.diag`.
-/
theorem stochasticGlobalAntiDiagConjectureFor_iff_lowerTriangular (n : ℕ) :
    StochasticGlobalAntiDiagConjectureFor n ↔
      ∀ L : Matrix (Fin n) (Fin n) ℝ,
        L ∈ _root_.Matrix.rowStochastic ℝ (Fin n) →
        L.IsLowerTriangular →
        Function.Injective L.diag →
        (L.IsGlobalAntiDiagEigenvalue ↔ ∃ lam : Fin n → ℝ, L = binomialTransform n lam) := by
  constructor
  · intro h L hstoch hLT hinj
    refine h L hstoch ?_
    rw [charpoly_of_isLowerTriangular hLT]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hinj
  · intro h L hstoch hsep
    refine ⟨fun hG ↦ ?_, fun ⟨lam, hlam⟩ ↦ hlam ▸ isGlobalAntiDiagEigenvalue_binomialTransform lam⟩
    have hLT : L.IsLowerTriangular := hG.isAntiDiagEigenvalue.1
    rw [charpoly_of_isLowerTriangular hLT] at hsep
    exact (h L hstoch hLT (Polynomial.separable_prod_X_sub_C_iff.mp hsep)).mp hG

/-- Equivalence of `PaperLib.Matrix.StochasticGlobalAntiDiagConjecture` with the lower-triangular
diagonal-injectivity formulation across all `n : ℕ`. -/
theorem stochasticGlobalAntiDiagConjecture_iff_lowerTriangular :
    StochasticGlobalAntiDiagConjecture ↔
      ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ),
        L ∈ _root_.Matrix.rowStochastic ℝ (Fin n) →
        L.IsLowerTriangular →
        Function.Injective L.diag →
        (L.IsGlobalAntiDiagEigenvalue ↔ ∃ lam : Fin n → ℝ, L = binomialTransform n lam) :=
  forall_congr' stochasticGlobalAntiDiagConjectureFor_iff_lowerTriangular

/-- Unconditional validity of `PaperLib.Matrix.StochasticGlobalAntiDiagConjectureFor` at order
`n = 0`. -/
theorem stochasticGlobalAntiDiagConjectureFor_zero : StochasticGlobalAntiDiagConjectureFor 0 := by
  intro L _ _
  refine ⟨fun _ ↦ ⟨Fin.elim0, ?_⟩,
    fun ⟨lam, h⟩ ↦ h ▸ isGlobalAntiDiagEigenvalue_binomialTransform lam⟩
  ext i; exact Fin.elim0 i

/-- Unconditional validity of `PaperLib.Matrix.StochasticGlobalAntiDiagConjectureFor` at order
`n = 1`. -/
theorem stochasticGlobalAntiDiagConjectureFor_one : StochasticGlobalAntiDiagConjectureFor 1 := by
  intro L _ _
  refine ⟨fun _ ↦ ⟨fun _ ↦ L 0 0, ?_⟩,
    fun ⟨lam, h⟩ ↦ h ▸ isGlobalAntiDiagEigenvalue_binomialTransform lam⟩
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, binomialTransform_diag]

end Stochastic

end PaperLib.Matrix
