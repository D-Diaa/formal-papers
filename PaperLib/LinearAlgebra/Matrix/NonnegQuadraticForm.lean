/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Entrywise Nonnegative Symmetric Quadratic Forms, Tensor Powers, and Substochastic Walks

Let `A : Matrix ι ι ℝ` be a real symmetric entrywise nonnegative matrix on a finite index type `ι`.
When `A` acts linearly on the complex Hilbert space `EuclideanSpace ℂ ι`, entrywise nonnegativity
yields elementary Perron–Frobenius domination, operator-norm, tensor-power, and substochastic
walk bounds proved unconditionally under standard Lean axioms:

1. **Modulus vector domination**: `PaperLib.Matrix.absVec v` replaces each complex coordinate of
   `v : EuclideanSpace ℂ ι` by its nonnegative real modulus `‖v i‖`, preserving the `L²` norm and
   satisfying `|Re (inner ℂ v (A v))| ≤ Re (inner ℂ (absVec v) (A (absVec v)))`.
2. **Polarization and `L²` operator-norm bound**: if the real quadratic form
   `∑ i, ∑ j, A i j u_i u_j` is bounded by `b ∑ i, u_i²` on all nonnegative vectors `u : ι → ℝ`
   (`b ≥ 0`), then the induced complex linear operator `PaperLib.Matrix.toComplexEuclid A` satisfies
   `‖toComplexEuclid A v‖ ≤ b ‖v‖` on all complex vectors `v`.
3. **Kronecker tensor powers**: for the `r`-fold Kronecker power `PaperLib.Matrix.kronPow A r` on
   `Fin r → ι`, slice-by-slice induction gives `‖toComplexEuclid (kronPow A r) W‖ ≤ b ^ r ‖W‖` and
   `|Re (inner ℂ W (toComplexEuclid (kronPow A r) W))| ≤ b ^ r ‖W‖ ^ 2` across arbitrary entangled
   vectors `W`, while product vectors `PaperLib.Matrix.kronVec v r` satisfy exact multiplicativity.
4. **Symmetric substochastic Dirichlet identity and walk survival**: when `∑ j, A i j ≤ 1` for all
   `i`, the Dirichlet defect identity
   `∑ i, u_i² - ∑ i, ∑ j, A i j u_i u_j =`
   `∑ i, u_i² (1 - ∑ j, A i j) + (1/2) ∑ i, ∑ j, A i j (u_i - u_j)²`
   characterizes unit eigenvectors with eigenvalue `1` by row-stochasticity and local constancy on
   their support, ensuring `∑ j, (A ^ T) i j = 1` for every `T : ℕ` on `supp u`, whereas any upper
   bound `b` on nonnegative quadratic forms bounds `T`-step walk survival by
   `∑ j, (A ^ T) i j ≤ b ^ T * √|ι|`.

## Main definitions

* `PaperLib.Matrix.absVec`: entrywise modulus vector `(‖v i‖)_{i ∈ ι}` in `EuclideanSpace ℂ ι`.
* `PaperLib.Matrix.toComplexEuclid`: complex linear map on `EuclideanSpace ℂ ι` induced by a real
  matrix `A : Matrix ι ι ℝ`.
* `PaperLib.Matrix.kronPow`: `r`-fold Kronecker tensor power `Matrix (Fin r → ι) (Fin r → ι) ℝ` of
  a matrix `A`.
* `PaperLib.Matrix.kronVec`: `r`-fold tensor-power vector in `EuclideanSpace ℂ (Fin r → ι)`.

## Main results

* `PaperLib.Matrix.abs_re_inner_toComplexEuclid_le_absVec`: entrywise modulus domination of the
  Hermitian quadratic form of an entrywise nonnegative matrix.
* `PaperLib.Matrix.norm_toComplexEuclid_le_of_nonneg_quadForm_le`: complex `L²` operator-norm bound
  from nonnegative real quadratic-form bounds.
* `PaperLib.Matrix.norm_toComplexEuclid_kronPow_le`,
  `PaperLib.Matrix.abs_re_inner_toComplexEuclid_kronPow_le`: `b ^ r` operator-norm and
  quadratic-form bounds on `r`-fold tensor powers across arbitrary vectors.
* `PaperLib.Matrix.inner_toComplexEuclid_kronPow_kronVec`: exact multiplicativity of the quadratic
  form on product vectors.
* `PaperLib.Matrix.substochastic_dirichlet_identity`,
  `PaperLib.Matrix.rowSum_pow_eq_one_of_quadForm_eq`,
  `PaperLib.Matrix.rowSum_pow_le_pow_mul_sqrt_card`: Dirichlet defect identity, unit-eigenvalue walk
  invariance, and spectral survival decay for symmetric row-substochastic matrices.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, Cambridge,
  2013, Chapter 8, ISBN 978-0-521-54823-6.

## Tags

nonnegative matrix, Perron-Frobenius, quadratic form, Kronecker power, substochastic matrix
-/

public section

open Finset

namespace PaperLib.Matrix

section ModulusAndOperator

variable {ι : Type*}

/-- Entrywise modulus vector in `EuclideanSpace ℂ ι`, mapping coordinate `i` to `(‖v i‖ : ℂ)`. -/
noncomputable def absVec (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ (‖v.ofLp i‖ : ℂ)

/-- Coordinate evaluation of `absVec`. -/
theorem absVec_ofLp (v : EuclideanSpace ℂ ι) (i : ι) :
    (absVec v).ofLp i = (‖v.ofLp i‖ : ℂ) := by
  rfl

@[simp]
theorem norm_absVec [Fintype ι] (v : EuclideanSpace ℂ ι) : ‖absVec v‖ = ‖v‖ := by
  have hsq : ‖absVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ ↦ ?_
    change ‖(‖v.ofLp i‖ : ℂ)‖ ^ 2 = ‖v.ofLp i‖ ^ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (absVec v), norm_nonneg v]

/-- Complex linear operator on `EuclideanSpace ℂ ι` induced by a real matrix `A : Matrix ι ι ℝ`. -/
noncomputable def toComplexEuclid [Fintype ι] (A : Matrix ι ι ℝ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun v := WithLp.toLp 2 fun i ↦ ∑ j, (A i j : ℂ) * v.ofLp j
  map_add' u v := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c v := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring

/-- Coordinate evaluation of `toComplexEuclid`. -/
theorem toComplexEuclid_ofLp [Fintype ι] (A : Matrix ι ι ℝ) (v : EuclideanSpace ℂ ι) (i : ι) :
    (toComplexEuclid A v).ofLp i = ∑ j, (A i j : ℂ) * v.ofLp j := by
  rfl

/-- Real part of `inner ℂ u (toComplexEuclid A v)` expanded as a double sum. -/
theorem re_inner_toComplexEuclid [Fintype ι] (A : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℂ ι) :
    RCLike.re (inner ℂ u (toComplexEuclid A v)) =
      ∑ i, ∑ j, A i j * (star (u.ofLp i) * v.ofLp j).re := by
  rw [PiLp.inner_apply, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, toComplexEuclid_ofLp, sum_mul, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hmul : ((A i j : ℂ) * v.ofLp j) * starRingEnd ℂ (u.ofLp i) =
      (A i j : ℂ) * (star (u.ofLp i) * v.ofLp j) := by
    simp only [RCLike.star_def]
    ring
  rw [hmul]
  exact Complex.re_ofReal_mul (A i j) (star (u.ofLp i) * v.ofLp j)

/-- On `absVec v`, the quadratic form of `A` equals the real quadratic form on `i ↦ ‖v i‖`. -/
theorem re_inner_absVec_toComplexEuclid [Fintype ι] (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℂ ι) :
    RCLike.re (inner ℂ (absVec v) (toComplexEuclid A (absVec v))) =
      ∑ i, ∑ j, A i j * (‖v.ofLp i‖ * ‖v.ofLp j‖) := by
  rw [re_inner_toComplexEuclid]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [absVec_ofLp, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Symmetry of the real part of `inner ℂ u (toComplexEuclid A v)` for a symmetric matrix `A`. -/
theorem re_inner_toComplexEuclid_comm [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℂ ι) :
    RCLike.re (inner ℂ u (toComplexEuclid A v)) =
      RCLike.re (inner ℂ v (toComplexEuclid A u)) := by
  rw [re_inner_toComplexEuclid, re_inner_toComplexEuclid, sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  have hsym : A i j = A j i := by
    have := congr_fun (congr_fun hA j) i
    simpa [Matrix.transpose_apply] using this
  have hre : (star (u.ofLp i) * v.ofLp j).re = (star (v.ofLp j) * u.ofLp i).re := by
    have : star (star (u.ofLp i) * v.ofLp j) = star (v.ofLp j) * u.ofLp i := by
      simp [mul_comm]
    rw [← this]
    exact (Complex.conj_re _).symm
  rw [hsym, hre]

/-- Entrywise modulus domination: for an entrywise nonnegative real matrix `A`, the magnitude of
`Re (inner ℂ v (toComplexEuclid A v))` is bounded by that on `absVec v`. -/
theorem abs_re_inner_toComplexEuclid_le_absVec [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (v : EuclideanSpace ℂ ι) :
    |RCLike.re (inner ℂ v (toComplexEuclid A v))| ≤
      RCLike.re (inner ℂ (absVec v) (toComplexEuclid A (absVec v))) := by
  rw [re_inner_toComplexEuclid, re_inner_absVec_toComplexEuclid]
  calc |∑ i, ∑ j, A i j * (star (v.ofLp i) * v.ofLp j).re|
      ≤ ∑ i, |∑ j, A i j * (star (v.ofLp i) * v.ofLp j).re| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * (star (v.ofLp i) * v.ofLp j).re| :=
        sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, A i j * (‖v.ofLp i‖ * ‖v.ofLp j‖) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hA i j)]
        refine mul_le_mul_of_nonneg_left ?_ (hA i j)
        calc |(star (v.ofLp i) * v.ofLp j).re|
            ≤ ‖star (v.ofLp i) * v.ofLp j‖ := Complex.abs_re_le_norm _
          _ = ‖v.ofLp i‖ * ‖v.ofLp j‖ := by rw [norm_mul, norm_star]

/-- The quadratic form of an entrywise nonnegative real matrix on `absVec v` is nonnegative. -/
theorem re_inner_absVec_nonneg [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (v : EuclideanSpace ℂ ι) :
    0 ≤ RCLike.re (inner ℂ (absVec v) (toComplexEuclid A (absVec v))) := by
  rw [re_inner_absVec_toComplexEuclid]
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (hA i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- If a symmetric entrywise nonnegative real matrix `A` satisfies `(u, A u) ≤ b ‖u‖²` on all
entrywise nonnegative real vectors `u`, then `‖toComplexEuclid A v‖ ≤ b ‖v‖` on all complex
vectors `v : EuclideanSpace ℂ ι`. -/
theorem norm_toComplexEuclid_le_of_nonneg_quadForm_le [Fintype ι] {A : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) {b : ℝ} (hb : 0 ≤ b)
    (hquad : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      (∑ i, ∑ j, A i j * (u i * u j)) ≤ b * ∑ i, u i ^ 2)
    (v : EuclideanSpace ℂ ι) :
    ‖toComplexEuclid A v‖ ≤ b * ‖v‖ := by
  -- Step 1: Every complex vector `z` satisfies `|Re ⟪z, A z⟫| ≤ b ‖z‖²`.
  have hRayleigh (z : EuclideanSpace ℂ ι) :
      |RCLike.re (inner ℂ z (toComplexEuclid A z))| ≤ b * ‖z‖ ^ 2 := by
    refine (abs_re_inner_toComplexEuclid_le_absVec hAnonneg z).trans ?_
    rw [re_inner_absVec_toComplexEuclid, EuclideanSpace.norm_sq_eq]
    exact hquad (fun i ↦ ‖z.ofLp i‖) fun i ↦ norm_nonneg _
  -- Step 2: Polarization bounds `4 Re ⟪x, A y⟫ ≤ 2 b (‖x‖² + ‖y‖²)`.
  have hPolar (x y : EuclideanSpace ℂ ι) :
      4 * RCLike.re (inner ℂ x (toComplexEuclid A y)) ≤ 2 * b * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hdiff :
        RCLike.re (inner ℂ (x + y) (toComplexEuclid A (x + y))) -
          RCLike.re (inner ℂ (x - y) (toComplexEuclid A (x - y))) =
        4 * RCLike.re (inner ℂ x (toComplexEuclid A y)) := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right]
      have hcomm := re_inner_toComplexEuclid_comm hAsym y x
      linarith
    have h1 : RCLike.re (inner ℂ (x + y) (toComplexEuclid A (x + y))) ≤ b * ‖x + y‖ ^ 2 :=
      (le_abs_self _).trans (hRayleigh (x + y))
    have h2 : -RCLike.re (inner ℂ (x - y) (toComplexEuclid A (x - y))) ≤ b * ‖x - y‖ ^ 2 :=
      (neg_le_abs _).trans (hRayleigh (x - y))
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm (𝕜 := ℂ) x y
      nlinarith
    nlinarith
  -- Step 3: Normalize `w = toComplexEuclid A v` and `v`.
  set w := toComplexEuclid A v
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    positivity
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    simp [w, hv0]
  have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  let x : EuclideanSpace ℂ ι := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  let y : EuclideanSpace ℂ ι := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx : ‖x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le),
      inv_mul_cancel₀ hw]
  have hy : ‖y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le),
      inv_mul_cancel₀ hv]
  have hxy : RCLike.re (inner ℂ x (toComplexEuclid A y)) = ‖w‖ / ‖v‖ := by
    simp only [x, y, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hww : RCLike.re (inner ℂ w w) = ‖w‖ ^ 2 := inner_self_eq_norm_sq w
    change (↑‖v‖⁻¹ * (↑‖w‖⁻¹ * inner ℂ w w)).re = ‖w‖ / ‖v‖
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    change ‖v‖⁻¹ * (‖w‖⁻¹ * RCLike.re (inner ℂ w w)) = ‖w‖ / ‖v‖
    rw [hww]
    field_simp
  have hbound := hPolar x y
  rw [hx, hy, hxy] at hbound
  have hdiv : ‖w‖ / ‖v‖ ≤ b := by linarith
  exact (div_le_iff₀ hvpos).mp hdiv

end ModulusAndOperator

section TensorPower

variable {ι : Type*}

/-- The `r`-fold Kronecker tensor power of a real matrix `A : Matrix ι ι ℝ`, indexed by
`Fin r → ι`. -/
def kronPow (A : Matrix ι ι ℝ) (r : ℕ) : Matrix (Fin r → ι) (Fin r → ι) ℝ :=
  fun u v ↦ ∏ k : Fin r, A (u k) (v k)

/-- Entry evaluation of `kronPow`. -/
theorem kronPow_apply (A : Matrix ι ι ℝ) (r : ℕ) (u v : Fin r → ι) :
    kronPow A r u v = ∏ k : Fin r, A (u k) (v k) := by
  rfl

theorem isSymm_kronPow {A : Matrix ι ι ℝ} (hA : A.IsSymm) (r : ℕ) :
    (kronPow A r).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, kronPow_apply]
  refine prod_congr rfl fun k _ ↦ ?_
  have := congr_fun (congr_fun hA (u k)) (v k)
  simpa [Matrix.transpose_apply] using this

theorem kronPow_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (r : ℕ)
    (u v : Fin r → ι) : 0 ≤ kronPow A r u v :=
  prod_nonneg fun k _ ↦ hA (u k) (v k)

/-- The `r`-fold tensor-power vector `v^{⊗ r}` in `EuclideanSpace ℂ (Fin r → ι)`. -/
noncomputable def kronVec (v : EuclideanSpace ℂ ι) (r : ℕ) :
    EuclideanSpace ℂ (Fin r → ι) :=
  WithLp.toLp 2 fun u ↦ ∏ k : Fin r, v.ofLp (u k)

/-- Coordinate evaluation of `kronVec`. -/
theorem kronVec_ofLp (v : EuclideanSpace ℂ ι) (r : ℕ) (u : Fin r → ι) :
    (kronVec v r).ofLp u = ∏ k : Fin r, v.ofLp (u k) := by
  rfl

@[simp]
theorem norm_kronVec [Fintype ι] (v : EuclideanSpace ℂ ι) (r : ℕ) :
    ‖kronVec v r‖ = ‖v‖ ^ r := by
  have hsq : ‖kronVec v r‖ ^ 2 = (‖v‖ ^ r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ u : Fin r → ι, ‖(kronVec v r).ofLp u‖ ^ 2
        = ∑ u : Fin r → ι, ∏ k : Fin r, ‖v.ofLp (u k)‖ ^ 2 := by
            refine sum_congr rfl fun u _ ↦ ?_
            rw [kronVec_ofLp, norm_prod, prod_pow]
      _ = (∑ i : ι, ‖v.ofLp i‖ ^ 2) ^ r := (Fintype.sum_pow (fun i ↦ ‖v.ofLp i‖ ^ 2) r).symm
      _ = (‖v‖ ^ 2) ^ r := by rw [EuclideanSpace.norm_sq_eq]
      _ = (‖v‖ ^ r) ^ 2 := by ring
  have h0 : 0 ≤ ‖v‖ ^ r := pow_nonneg (norm_nonneg v) r
  nlinarith [norm_nonneg (kronVec v r)]

/-- Exact multiplicativity of the quadratic form on `r`-fold tensor-power product vectors. -/
theorem inner_toComplexEuclid_kronPow_kronVec [Fintype ι] (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℂ ι) (r : ℕ) :
    inner ℂ (kronVec v r) (toComplexEuclid (kronPow A r) (kronVec v r)) =
      inner ℂ v (toComplexEuclid A v) ^ r := by
  induction r with
  | zero =>
    rw [PiLp.inner_apply, pow_zero]
    have huniq : (univ : Finset (Fin 0 → ι)) = {Fin.elim0} := by
      ext u
      simp only [mem_univ, mem_singleton, true_iff]
      exact Subsingleton.elim u Fin.elim0
    rw [huniq, sum_singleton, RCLike.inner_apply, toComplexEuclid_ofLp, huniq, sum_singleton]
    simp [kronVec_ofLp, kronPow_apply]
  | succ r ih =>
    let e : ι × (Fin r → ι) ≃ (Fin (r + 1) → ι) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨i, u⟩ ↦ by simp
        right_inv := fun u ↦ Fin.cons_self_tail u }
    rw [PiLp.inner_apply, ← e.sum_comp]
    have hsplit (p : ι × (Fin r → ι)) :
        (toComplexEuclid (kronPow A (r + 1)) (kronVec v (r + 1))).ofLp (e p) =
          (toComplexEuclid A v).ofLp p.1 *
            (toComplexEuclid (kronPow A r) (kronVec v r)).ofLp p.2 := by
      rw [toComplexEuclid_ofLp, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, kronPow_apply, kronVec_ofLp, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      rw [toComplexEuclid_ofLp, toComplexEuclid_ofLp, sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun w _ ↦ ?_
      rw [kronPow_apply, kronVec_ofLp]
      push_cast
      ring
    calc ∑ p : ι × (Fin r → ι),
          inner ℂ ((kronVec v (r + 1)).ofLp (e p))
            ((toComplexEuclid (kronPow A (r + 1)) (kronVec v (r + 1))).ofLp (e p))
        = ∑ i : ι, ∑ u : Fin r → ι,
            inner ℂ (v.ofLp i) ((toComplexEuclid A v).ofLp i) *
              inner ℂ ((kronVec v r).ofLp u)
                ((toComplexEuclid (kronPow A r) (kronVec v r)).ofLp u) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ ?_
          simp only [RCLike.inner_apply]
          rw [hsplit (i, u)]
          simp only [e, Equiv.coe_fn_mk, kronVec_ofLp, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ, map_mul]
          ring
      _ = (∑ i : ι, inner ℂ (v.ofLp i) ((toComplexEuclid A v).ofLp i)) *
            (∑ u : Fin r → ι, inner ℂ ((kronVec v r).ofLp u)
              ((toComplexEuclid (kronPow A r) (kronVec v r)).ofLp u)) := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
      _ = inner ℂ v (toComplexEuclid A v) ^ (r + 1) := by
          rw [← PiLp.inner_apply, ← PiLp.inner_apply, ih, pow_succ']

/-- Operator-norm bound `‖toComplexEuclid (kronPow A r) W‖ ≤ b ^ r * ‖W‖` across arbitrary
(possibly entangled) complex vectors `W`. -/
theorem norm_toComplexEuclid_kronPow_le [Fintype ι] {A : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) {b : ℝ} (hb : 0 ≤ b)
    (hquad : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      (∑ i, ∑ j, A i j * (u i * u j)) ≤ b * ∑ i, u i ^ 2)
    (r : ℕ) (W : EuclideanSpace ℂ (Fin r → ι)) :
    ‖toComplexEuclid (kronPow A r) W‖ ≤ b ^ r * ‖W‖ := by
  have hsingle := norm_toComplexEuclid_le_of_nonneg_quadForm_le hAsym hAnonneg hb hquad
  induction r with
  | zero =>
    rw [pow_zero, one_mul]
    have hId : toComplexEuclid (kronPow A 0) W = W := by
      ext u
      have huniq : (univ : Finset (Fin 0 → ι)) = {Fin.elim0} := by
        ext w
        simp only [mem_univ, mem_singleton, true_iff]
        exact Subsingleton.elim w Fin.elim0
      rw [toComplexEuclid_ofLp, huniq, sum_singleton, Subsingleton.elim u Fin.elim0]
      simp [kronPow_apply]
    rw [hId]
  | succ r ih =>
    let e : ι × (Fin r → ι) ≃ (Fin (r + 1) → ι) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun ⟨i, u⟩ ↦ by simp
        right_inv := fun u ↦ Fin.cons_self_tail u }
    -- Intermediate state after applying `kronPow A r` to the tail coordinates for each head `j`.
    let sliceIn (j : ι) : EuclideanSpace ℂ (Fin r → ι) :=
      WithLp.toLp 2 fun v ↦ W.ofLp (Fin.cons j v)
    let sliceMid (j : ι) : EuclideanSpace ℂ (Fin r → ι) :=
      toComplexEuclid (kronPow A r) (sliceIn j)
    let colMid (u' : Fin r → ι) : EuclideanSpace ℂ ι :=
      WithLp.toLp 2 fun j ↦ (sliceMid j).ofLp u'
    have hfact (i : ι) (u' : Fin r → ι) :
        (toComplexEuclid (kronPow A (r + 1)) W).ofLp (Fin.cons i u') =
          (toComplexEuclid A (colMid u')).ofLp i := by
      rw [toComplexEuclid_ofLp, ← e.sum_comp, Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, kronPow_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, toComplexEuclid_ofLp, colMid, sliceMid, sliceIn]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      push_cast
      ring
    have hsq : ‖toComplexEuclid (kronPow A (r + 1)) W‖ ^ 2 ≤ (b ^ (r + 1) * ‖W‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e.sum_comp, Fintype.sum_prod_type]
      calc ∑ i : ι, ∑ u' : Fin r → ι,
            ‖(toComplexEuclid (kronPow A (r + 1)) W).ofLp (e (i, u'))‖ ^ 2
          = ∑ u' : Fin r → ι, ‖toComplexEuclid A (colMid u')‖ ^ 2 := by
              rw [sum_comm]
              refine sum_congr rfl fun u' _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]
              refine sum_congr rfl fun i _ ↦ ?_
              change ‖(toComplexEuclid (kronPow A (r + 1)) W).ofLp (Fin.cons i u')‖ ^ 2 = _
              rw [hfact i u']
        _ ≤ ∑ u' : Fin r → ι, (b * ‖colMid u'‖) ^ 2 := by
              refine sum_le_sum fun u' _ ↦ ?_
              exact pow_le_pow_left₀ (norm_nonneg _) (hsingle (colMid u')) 2
        _ = b ^ 2 * ∑ j : ι, ‖sliceMid j‖ ^ 2 := by
              simp_rw [mul_pow, ← mul_sum, EuclideanSpace.norm_sq_eq]
              congr 1
              rw [sum_comm]
        _ ≤ b ^ 2 * ∑ j : ι, (b ^ r * ‖sliceIn j‖) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (sq_nonneg b)
              exact pow_le_pow_left₀ (norm_nonneg _) (ih (sliceIn j)) 2
        _ = (b ^ (r + 1) * ‖W‖) ^ 2 := by
              simp_rw [mul_pow, ← mul_sum]
              have hW : ∑ j : ι, ‖sliceIn j‖ ^ 2 = ‖W‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, ← e.sum_comp, Fintype.sum_prod_type]
                refine sum_congr rfl fun j _ ↦ ?_
                rw [EuclideanSpace.norm_sq_eq]
                rfl
              rw [hW]
              ring
    have h0 : 0 ≤ b ^ (r + 1) * ‖W‖ := mul_nonneg (pow_nonneg hb _) (norm_nonneg W)
    nlinarith [norm_nonneg (toComplexEuclid (kronPow A (r + 1)) W)]

/-- Entangled quadratic-form bound for `r`-fold tensor powers of symmetric entrywise nonnegative
matrices. -/
theorem abs_re_inner_toComplexEuclid_kronPow_le [Fintype ι] {A : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) {b : ℝ} (hb : 0 ≤ b)
    (hquad : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      (∑ i, ∑ j, A i j * (u i * u j)) ≤ b * ∑ i, u i ^ 2)
    (r : ℕ) (W : EuclideanSpace ℂ (Fin r → ι)) :
    |RCLike.re (inner ℂ W (toComplexEuclid (kronPow A r) W))| ≤ b ^ r * ‖W‖ ^ 2 := by
  calc |RCLike.re (inner ℂ W (toComplexEuclid (kronPow A r) W))|
      ≤ ‖inner ℂ W (toComplexEuclid (kronPow A r) W)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖W‖ * ‖toComplexEuclid (kronPow A r) W‖ := norm_inner_le_norm _ _
    _ ≤ ‖W‖ * (b ^ r * ‖W‖) := mul_le_mul_of_nonneg_left
        (norm_toComplexEuclid_kronPow_le hAsym hAnonneg hb hquad r W) (norm_nonneg W)
    _ = b ^ r * ‖W‖ ^ 2 := by ring

end TensorPower

section SubstochasticWalk

variable {ι : Type*} [Fintype ι]

/-- Dirichlet defect identity for symmetric matrices:
`∑ i, u_i² - ∑ i, ∑ j, A i j u_i u_j` equals
`∑ i, u_i² (1 - ∑ j, A i j) + (1/2) ∑ i, ∑ j, A i j (u_i - u_j)²`. -/
theorem substochastic_dirichlet_identity {A : Matrix ι ι ℝ} (hAsym : A.IsSymm) (u : ι → ℝ) :
    (∑ i, u i ^ 2) - (∑ i, ∑ j, A i j * (u i * u j)) =
      (∑ i, u i ^ 2 * (1 - ∑ j, A i j)) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, A i j * (u i - u j) ^ 2 := by
  have hcol : ∑ i, ∑ j, A i j * u j ^ 2 = ∑ i, u i ^ 2 * ∑ j, A i j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hji : A i j = A j i := by
      have := congr_fun (congr_fun hAsym j) i
      simpa [Matrix.transpose_apply] using this
    rw [hji]
    ring
  have hrow : ∑ i, ∑ j, A i j * u i ^ 2 = ∑ i, u i ^ 2 * ∑ j, A i j := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp : ∑ i, ∑ j, A i j * (u i - u j) ^ 2 =
      (∑ i, ∑ j, A i j * u i ^ 2) + (∑ i, ∑ j, A i j * u j ^ 2) -
        2 * (∑ i, ∑ j, A i j * (u i * u j)) := by
    have h1 (i : ι) : ∑ j, A i j * (u i - u j) ^ 2 =
        (∑ j, A i j * u i ^ 2) + (∑ j, A i j * u j ^ 2) -
          2 * (∑ j, A i j * (u i * u j)) := by
      have hpoint (j : ι) :
          A i j * (u i - u j) ^ 2 =
            (A i j * u i ^ 2 + A i j * u j ^ 2) - 2 * (A i j * (u i * u j)) := by
        ring
      simp_rw [hpoint, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hdiff : ∑ i, u i ^ 2 * (1 - ∑ j, A i j) =
      (∑ i, u i ^ 2) - ∑ i, u i ^ 2 * ∑ j, A i j := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- For a symmetric entrywise nonnegative row-substochastic matrix `A`, the quadratic form is at
most `∑ i, u_i²`. -/
theorem quadForm_le_sum_sq_of_rowSum_le_one {A : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) (hAsub : ∀ i, ∑ j, A i j ≤ 1)
    (u : ι → ℝ) :
    (∑ i, ∑ j, A i j * (u i * u j)) ≤ ∑ i, u i ^ 2 := by
  have hid := substochastic_dirichlet_identity hAsym u
  have h1 : 0 ≤ ∑ i, u i ^ 2 * (1 - ∑ j, A i j) :=
    sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hAsub i))
  have h2 : 0 ≤ ∑ i, ∑ j, A i j * (u i - u j) ^ 2 :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hAnonneg i j) (sq_nonneg _)
  linarith

/-- If a real vector `u` achieves `∑ i, ∑ j, A i j u_i u_j = ∑ i, u_i²` on a symmetric entrywise
nonnegative row-substochastic matrix `A`, then every `i` with `u i ≠ 0` has full row sum
`∑ j, A i j = 1` and satisfies `u j = u i` whenever `0 < A i j`. -/
theorem rowSum_eq_one_and_eq_of_quadForm_eq {A : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) (hAsub : ∀ i, ∑ j, A i j ≤ 1)
    {u : ι → ℝ} (heq : (∑ i, ∑ j, A i j * (u i * u j)) = ∑ i, u i ^ 2) :
    (∀ i, u i ≠ 0 → ∑ j, A i j = 1) ∧ (∀ i j, 0 < A i j → u i = u j) := by
  have hid := substochastic_dirichlet_identity hAsym u
  have h1nonneg : ∀ i ∈ (univ : Finset ι), 0 ≤ u i ^ 2 * (1 - ∑ j, A i j) :=
    fun i _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hAsub i))
  have h2nonneg : ∀ i ∈ (univ : Finset ι), 0 ≤ ∑ j, A i j * (u i - u j) ^ 2 :=
    fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hAnonneg i j) (sq_nonneg _)
  have hsum1 : ∑ i, u i ^ 2 * (1 - ∑ j, A i j) = 0 := by
    nlinarith [sum_nonneg h1nonneg, sum_nonneg h2nonneg]
  have hsum2 : ∑ i, ∑ j, A i j * (u i - u j) ^ 2 = 0 := by
    nlinarith [sum_nonneg h1nonneg, sum_nonneg h2nonneg]
  have hterm1 := (sum_eq_zero_iff_of_nonneg h1nonneg).mp hsum1
  have hterm2 := (sum_eq_zero_iff_of_nonneg h2nonneg).mp hsum2
  refine ⟨fun i hui ↦ ?_, fun i j hpos ↦ ?_⟩
  · have hi := hterm1 i (mem_univ i)
    have hsq : u i ^ 2 ≠ 0 := pow_ne_zero 2 hui
    have hsub0 : 1 - ∑ j, A i j = 0 := (mul_eq_zero.mp hi).resolve_left hsq
    linarith
  · have hi := hterm2 i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hAnonneg i k) (sq_nonneg (u i - u k))).mp hi j (mem_univ j)
    have hsq0 : (u i - u j) ^ 2 = 0 := (mul_eq_zero.mp hj).resolve_left (ne_of_gt hpos)
    linarith [sq_eq_zero_iff.mp hsq0]

/-- Under the hypotheses of `rowSum_eq_one_and_eq_of_quadForm_eq`, every `T`-step walk starting at
`i` with `u i ≠ 0` has total survival mass `∑ j, (A ^ T) i j = 1`. -/
theorem rowSum_pow_eq_one_of_quadForm_eq [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) (hAsub : ∀ i, ∑ j, A i j ≤ 1)
    {u : ι → ℝ} (heq : (∑ i, ∑ j, A i j * (u i * u j)) = ∑ i, u i ^ 2) :
    ∀ (T : ℕ) (i : ι), u i ≠ 0 → ∑ j, (A ^ T) i j = 1 := by
  obtain ⟨hrow, hedge⟩ := rowSum_eq_one_and_eq_of_quadForm_eq hAsym hAnonneg hAsub heq
  intro T
  induction T with
  | zero =>
    intro i _
    simp [Matrix.one_apply]
  | succ T ih =>
    intro i hui
    rw [pow_succ']
    calc ∑ j, (A * A ^ T) i j
        = ∑ k, A i k * ∑ j, (A ^ T) k j := by
            simp_rw [Matrix.mul_apply]
            rw [sum_comm]
            exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
      _ = ∑ k, A i k * 1 := by
            refine sum_congr rfl fun k _ ↦ ?_
            by_cases hAik : A i k = 0
            · simp [hAik]
            · have hpos : 0 < A i k := lt_of_le_of_ne (hAnonneg i k) (Ne.symm hAik)
              have huk : u k ≠ 0 := by rwa [← hedge i k hpos]
              rw [ih k huk]
      _ = 1 := by simp [hrow i hui]

private lemma toComplexEuclid_iter_one [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∀ (T : ℕ) (i : ι),
      ((toComplexEuclid A)^[T] (WithLp.toLp 2 fun _ ↦ (1 : ℂ))).ofLp i =
        ((∑ j, (A ^ T) i j : ℝ) : ℂ) := by
  intro T
  induction T with
  | zero =>
    intro i
    simp [Matrix.one_apply]
  | succ T ih =>
    intro i
    rw [Function.iterate_succ_apply', toComplexEuclid_ofLp]
    simp_rw [ih]
    rw [pow_succ']
    push_cast
    simp_rw [Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    push_cast
    rfl

/-- Spectral upper bound on `T`-step walk survival: if a symmetric entrywise nonnegative matrix `A`
has nonnegative quadratic form at most `b ∑ i, u_i²` (`0 ≤ b`), then for every start state `i : ι`
and `T : ℕ`, `∑ j, (A ^ T) i j ≤ b ^ T * √|ι|`. -/
theorem rowSum_pow_le_pow_mul_sqrt_card [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hAsym : A.IsSymm) (hAnonneg : ∀ i j, 0 ≤ A i j) {b : ℝ} (hb : 0 ≤ b)
    (hquad : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) →
      (∑ i, ∑ j, A i j * (u i * u j)) ≤ b * ∑ i, u i ^ 2)
    (T : ℕ) (i : ι) :
    ∑ j, (A ^ T) i j ≤ b ^ T * Real.sqrt (Fintype.card ι) := by
  let ones : EuclideanSpace ℂ ι := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hones_norm : ‖ones‖ = Real.sqrt (Fintype.card ι) := by
    have hsq : ‖ones‖ ^ 2 = (Real.sqrt (Fintype.card ι)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp [ones]
    nlinarith [norm_nonneg ones, Real.sqrt_nonneg (Fintype.card ι)]
  have hiter_norm : ∀ t : ℕ, ‖(toComplexEuclid A)^[t] ones‖ ≤ b ^ t * ‖ones‖ := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      calc ‖toComplexEuclid A ((toComplexEuclid A)^[t] ones)‖
          ≤ b * ‖(toComplexEuclid A)^[t] ones‖ :=
            norm_toComplexEuclid_le_of_nonneg_quadForm_le hAsym hAnonneg hb hquad _
        _ ≤ b * (b ^ t * ‖ones‖) := mul_le_mul_of_nonneg_left iht hb
        _ = b ^ (t + 1) * ‖ones‖ := by rw [pow_succ']; ring
  let ei : EuclideanSpace ℂ ι := WithLp.toLp 2 fun k ↦ if k = i then (1 : ℂ) else 0
  have hei_norm : ‖ei‖ = 1 := by
    have hsq : ‖ei‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,
        sum_eq_single i (fun k _ hki ↦ by simp [ei, hki]) (fun hi ↦ absurd (mem_univ i) hi)]
      simp [ei]
    nlinarith [norm_nonneg ei]
  have hinner : RCLike.re (inner ℂ ei ((toComplexEuclid A)^[T] ones)) = ∑ j, (A ^ T) i j := by
    rw [PiLp.inner_apply]
    rw [sum_eq_single i
      (fun k _ hki ↦ by simp [ei, RCLike.inner_apply, hki])
      (fun hi ↦ absurd (mem_univ i) hi)]
    rw [RCLike.inner_apply, toComplexEuclid_iter_one A T i]
    simp [ei]
  rw [← hinner]
  calc RCLike.re (inner ℂ ei ((toComplexEuclid A)^[T] ones))
      ≤ ‖inner ℂ ei ((toComplexEuclid A)^[T] ones)‖ := Complex.re_le_norm _
    _ ≤ ‖ei‖ * ‖(toComplexEuclid A)^[T] ones‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (b ^ T * ‖ones‖) := by
        rw [hei_norm]
        exact mul_le_mul_of_nonneg_left (hiter_norm T) zero_le_one
    _ = b ^ T * Real.sqrt (Fintype.card ι) := by rw [one_mul, hones_norm]

-- Private non-vacuity and sharpness sanity check on `Fin 2`.
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
    A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧
      ∀ v : EuclideanSpace ℂ (Fin 2), ‖toComplexEuclid A v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  intro A
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hnonneg : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨hsym, hnonneg,
    norm_toComplexEuclid_le_of_nonneg_quadForm_le hsym hnonneg (by norm_num) ?_⟩
  intro u _
  simp only [Fin.sum_univ_two, A, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero,
    zero_ne_one]
  nlinarith [sq_nonneg (u 0 - u 1)]

end SubstochasticWalk

end PaperLib.Matrix
