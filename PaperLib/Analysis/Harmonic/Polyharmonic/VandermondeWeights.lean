module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity

/-!
# Polyharmonic Mean-Value Vandermonde Matrix and Weights

This module develops the algebraic theory of the squared-radius Vandermonde matrix $V$, its
first-column minors $v_{k,1}$, and the normalized polyharmonic solid mean-value weights
$c_k = v_{k,1} / \det V$ associated to an ordered family of radii $\alpha : \mathrm{Fin}\, m \to
\mathbb{R}$.

Given radii $0 \le \alpha_0 < \alpha_1 < \cdots < \alpha_m$, the matrix
$V_{i,j} = (\alpha_i^2)^j$ is nonsingular with positive determinant, and the signed weights
$(-1)^k c_k$ coincide with the values at $0$ of the Lagrange basis polynomials for the squared
nodes $\alpha_0^2, \dots, \alpha_m^2$. Consequently, the weights satisfy the exact polynomial
moment identities through degree $m$ and an explicit closed form at degree $m + 1$. Specializing to
the geometric radius sequence $\alpha_i = x^{m - i}$ for $x \in (0, 1)$ yields an exact product
formula for the weights, a sharp denominator bound together with a characterization of strict
inequality, a uniform $2^m x^{k(k+1)}$ upper bound for $x \in (0, 1/4]$, and positivity of the
first-moment linear combination $\sum_k (-1)^k c_k \alpha_k$ for small $x$.

## Main declarations

* `InnerProductSpace.polyMeanValueMatrix`, `InnerProductSpace.polyMeanValueMatrix_def`,
  `InnerProductSpace.polyMeanValueMatrix_apply`,
  `InnerProductSpace.polyMeanValueMatrix_apply_eq_pow_two_mul`,
  `InnerProductSpace.det_polyMeanValueMatrix`, `InnerProductSpace.det_polyMeanValueMatrix_pos`:
  the squared-radius Vandermonde matrix, its determinant formula, and strict positivity for
  strictly increasing nonnegative radii.
* `InnerProductSpace.polyMeanValueMinor`, `InnerProductSpace.polyMeanValueMinor_def`,
  `InnerProductSpace.polyMeanValueMinor_eq_prod`, `InnerProductSpace.polyMeanValueMinor_pos`:
  first-column minors, Vandermonde factorization, and positivity for strictly increasing positive
  radii.
* `InnerProductSpace.polyMeanValueWeight`, `InnerProductSpace.polyMeanValueWeight_def`,
  `InnerProductSpace.polyMeanValueWeight_pos`,
  `InnerProductSpace.sign_mul_polyMeanValueWeight_eq_prod`,
  `InnerProductSpace.polyMeanValueWeight_eq_prod`:
  normalized mean-value weights, positivity, and closed-form product formulas.
* `InnerProductSpace.sum_sign_mul_polyMeanValueWeight`,
  `InnerProductSpace.sum_sign_mul_polyMeanValueWeight_mul_pow`,
  `InnerProductSpace.sum_sign_mul_polyMeanValueWeight_mul_pow_succ`,
  `InnerProductSpace.polyMeanValueWeight_fin2_zero`,
  `InnerProductSpace.polyMeanValueWeight_fin2_one`:
  exact Lagrange moment identities and explicit biharmonic (`Fin 2`) formulas.
* `InnerProductSpace.geomRadiusSeq`, `InnerProductSpace.geomRadiusSeq_def`,
  `InnerProductSpace.geomRadiusSeq_last`, `InnerProductSpace.geomRadiusSeq_pos`,
  `InnerProductSpace.strictMono_geomRadiusSeq`:
  geometric radius sequence $\alpha_i = x^{m - i}$ and its basic monotonicity properties.
* `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_le`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_lt_iff`,
  `InnerProductSpace.one_le_polyMeanValueWeight_geomRadiusSeq_zero`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_le_two_pow`,
  `InnerProductSpace.sum_sign_mul_polyMeanValueWeight_geomRadiusSeq_mul_self_pos`,
  `InnerProductSpace.exists_sum_sign_mul_polyMeanValueWeight_geomRadiusSeq_mul_self_ne_zero`:
  exact geometric-progression weight formula, sharp upper bound with strictness characterization,
  lower bound at $k = 0$, $2^m x^{k(k+1)}$ estimate for $x \le 1/4$, and positivity of the
  first-moment alternating sum for small $x$.
* `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_one_half_zero`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_two_half_zero`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_two_half_zero_lt`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_two_half_one`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_two_half_one_eq`:
  concrete non-vacuity and sharpness witnesses for $m = 1$ and $m = 2$ at $x = 1 / 2$.

## Source correspondence

* `subsec:harmonic-polyharmonic-vandermonde` — module overview for the polyharmonic solid
  mean-value Vandermonde matrix, minors, weights, moment identities, and geometric-progression
  estimates.
* `def:harmonic-poly-vandermonde` — `InnerProductSpace.polyMeanValueMatrix`,
  `InnerProductSpace.polyMeanValueMatrix_def`, `InnerProductSpace.polyMeanValueMatrix_apply`,
  `InnerProductSpace.polyMeanValueMatrix_apply_eq_pow_two_mul`,
  `InnerProductSpace.det_polyMeanValueMatrix`, `InnerProductSpace.det_polyMeanValueMatrix_pos`,
  `InnerProductSpace.polyMeanValueMinor`, `InnerProductSpace.polyMeanValueMinor_def`,
  `InnerProductSpace.polyMeanValueMinor_eq_prod`, `InnerProductSpace.polyMeanValueMinor_pos`,
  `InnerProductSpace.polyMeanValueWeight`, `InnerProductSpace.polyMeanValueWeight_def`,
  `InnerProductSpace.polyMeanValueWeight_pos`,
  `InnerProductSpace.sign_mul_polyMeanValueWeight_eq_prod`,
  `InnerProductSpace.polyMeanValueWeight_eq_prod`.
* `prop:harmonic-poly-vandermonde-moments` —
  `InnerProductSpace.sum_sign_mul_polyMeanValueWeight`,
  `InnerProductSpace.sum_sign_mul_polyMeanValueWeight_mul_pow`,
  `InnerProductSpace.sum_sign_mul_polyMeanValueWeight_mul_pow_succ`,
  `InnerProductSpace.polyMeanValueWeight_fin2_zero`,
  `InnerProductSpace.polyMeanValueWeight_fin2_one`.
* `prop:harmonic-poly-vandermonde-geom` — `InnerProductSpace.geomRadiusSeq`,
  `InnerProductSpace.geomRadiusSeq_def`, `InnerProductSpace.geomRadiusSeq_last`,
  `InnerProductSpace.geomRadiusSeq_pos`, `InnerProductSpace.strictMono_geomRadiusSeq`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_le`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_lt_iff`,
  `InnerProductSpace.one_le_polyMeanValueWeight_geomRadiusSeq_zero`,
  `InnerProductSpace.polyMeanValueWeight_geomRadiusSeq_le_two_pow`,
  `InnerProductSpace.sum_sign_mul_polyMeanValueWeight_geomRadiusSeq_mul_self_pos`,
  `InnerProductSpace.exists_sum_sign_mul_polyMeanValueWeight_geomRadiusSeq_mul_self_ne_zero`.
-/

@[expose] public section

namespace InnerProductSpace

/-! ### Vandermonde Matrix, Determinant, Minors, and Weights -/

/-- The squared-radius Vandermonde matrix $V_{i,j} = (\alpha_i^2)^j$ associated with
`α : Fin m → ℝ`. -/
def polyMeanValueMatrix {m : ℕ} (α : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.vandermonde (fun i ↦ α i ^ 2)

/-- Definitional characterization of `polyMeanValueMatrix` as `Matrix.vandermonde`. -/
lemma polyMeanValueMatrix_def {m : ℕ} (α : Fin m → ℝ) :
    polyMeanValueMatrix α = Matrix.vandermonde (fun i ↦ α i ^ 2) := rfl

@[simp, grind =]
lemma polyMeanValueMatrix_apply {m : ℕ} (α : Fin m → ℝ) (i j : Fin m) :
    polyMeanValueMatrix α i j = (α i ^ 2) ^ (j : ℕ) := rfl

/-- Entrywise formula for `polyMeanValueMatrix` in the form $\alpha_i^{2j}$. -/
lemma polyMeanValueMatrix_apply_eq_pow_two_mul {m : ℕ} (α : Fin m → ℝ) (i j : Fin m) :
    polyMeanValueMatrix α i j = α i ^ (2 * (j : ℕ)) := by
  rw [polyMeanValueMatrix_apply, ← pow_mul]

/-- Vandermonde determinant formula for `polyMeanValueMatrix`. -/
theorem det_polyMeanValueMatrix {m : ℕ} (α : Fin m → ℝ) :
    (polyMeanValueMatrix α).det = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (α j ^ 2 - α i ^ 2) :=
  Matrix.det_vandermonde (fun i ↦ α i ^ 2)

private lemma sq_lt_sq_of_strictMono {m : ℕ} {α : Fin m → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i) {i j : Fin m} (hij : i < j) :
    α i ^ 2 < α j ^ 2 := by
  have hlt : α i < α j := hα hij
  nlinarith [hα0 i, hα0 j]

/-- For strictly increasing nonnegative radii `α : Fin m → ℝ`, the Vandermonde matrix
`polyMeanValueMatrix α` has strictly positive determinant. -/
theorem det_polyMeanValueMatrix_pos {m : ℕ} {α : Fin m → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i) :
    0 < (polyMeanValueMatrix α).det := by
  rw [det_polyMeanValueMatrix]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr (sq_lt_sq_of_strictMono hα hα0 (Finset.mem_Ioi.mp hj))

/-- The minor obtained from `polyMeanValueMatrix α` by deleting row `k` and column `0`. -/
def polyMeanValueMinor {m : ℕ} (α : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  ((polyMeanValueMatrix α).submatrix k.succAbove (0 : Fin (m + 1)).succAbove).det

/-- Definitional characterization of `polyMeanValueMinor`. -/
lemma polyMeanValueMinor_def {m : ℕ} (α : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    polyMeanValueMinor α k =
      ((polyMeanValueMatrix α).submatrix k.succAbove (0 : Fin (m + 1)).succAbove).det := rfl

/-- Factorization of `polyMeanValueMinor α k` by pulling out $\alpha_{k.\mathrm{succAbove}\, i}^2$
from each row, leaving the smaller Vandermonde determinant. -/
theorem polyMeanValueMinor_eq_prod {m : ℕ} (α : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    polyMeanValueMinor α k =
      (∏ i : Fin m, α (k.succAbove i) ^ 2) * (polyMeanValueMatrix (α ∘ k.succAbove)).det := by
  rw [polyMeanValueMinor_def]
  have hmat :
      (polyMeanValueMatrix α).submatrix k.succAbove (0 : Fin (m + 1)).succAbove =
        Matrix.of (fun i j : Fin m ↦
          α (k.succAbove i) ^ 2 * polyMeanValueMatrix (α ∘ k.succAbove) i j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, polyMeanValueMatrix_apply,
      Function.comp_apply, Fin.succAbove_zero, Fin.val_succ, pow_succ']
  rw [hmat, Matrix.det_mul_column]

/-- For strictly increasing positive radii `α : Fin (m + 1) → ℝ`, every first-column minor
`polyMeanValueMinor α k` is strictly positive. -/
theorem polyMeanValueMinor_pos {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 < α i) (k : Fin (m + 1)) :
    0 < polyMeanValueMinor α k := by
  rw [polyMeanValueMinor_eq_prod]
  exact mul_pos (Finset.prod_pos fun i _ ↦ sq_pos_of_pos (hα0 _))
    (det_polyMeanValueMatrix_pos (hα.comp k.strictMono_succAbove) (fun i ↦ (hα0 _).le))

/-- The $k$-th normalized polyharmonic solid mean-value weight $c_k = v_{k,1} / \det V$. -/
noncomputable def polyMeanValueWeight {m : ℕ} (α : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  polyMeanValueMinor α k / (polyMeanValueMatrix α).det

/-- Definitional characterization of `polyMeanValueWeight`. -/
lemma polyMeanValueWeight_def {m : ℕ} (α : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    polyMeanValueWeight α k = polyMeanValueMinor α k / (polyMeanValueMatrix α).det := rfl

/-- For strictly increasing positive radii `α : Fin (m + 1) → ℝ`, every weight
`polyMeanValueWeight α k` is strictly positive. -/
theorem polyMeanValueWeight_pos {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 < α i) (k : Fin (m + 1)) :
    0 < polyMeanValueWeight α k :=
  div_pos (polyMeanValueMinor_pos hα hα0 k)
    (det_polyMeanValueMatrix_pos hα (fun i ↦ (hα0 i).le))

private lemma prod_succAbove_eq_prod_erase {m : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin (m + 1) → M) (k : Fin (m + 1)) :
    ∏ i : Fin m, f (k.succAbove i) = ∏ i ∈ Finset.univ.erase k, f i := by
  refine Finset.prod_nbij k.succAbove
    (fun i _ ↦ Finset.mem_erase.mpr ⟨k.succAbove_ne i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ k.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
  intro y hy
  rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hy).1 with ⟨i, rfl⟩
  exact ⟨i, Finset.mem_univ _, rfl⟩

private lemma erase_eq_Iio_disjUnion_Ioi {m : ℕ} (k : Fin (m + 1)) :
    Finset.univ.erase k =
      (Finset.Iio k).disjUnion (Finset.Ioi k) (Finset.disjoint_Ioi_Iio k).symm := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_disjUnion,
    Finset.mem_Iio, Finset.mem_Ioi, ne_iff_lt_or_gt]

private lemma det_polyMeanValueMatrix_eq_mul {m : ℕ} (α : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    (polyMeanValueMatrix α).det =
      (polyMeanValueMatrix (α ∘ k.succAbove)).det *
        ((∏ i ∈ Finset.Iio k, (α k ^ 2 - α i ^ 2)) *
         (∏ j ∈ Finset.Ioi k, (α j ^ 2 - α k ^ 2))) := by
  rw [det_polyMeanValueMatrix, det_polyMeanValueMatrix, Fin.prod_univ_succAbove _ k]
  have hrow : ∀ i' : Fin m,
      ∏ j ∈ Finset.Ioi (k.succAbove i'), (α j ^ 2 - α (k.succAbove i') ^ 2) =
        (if k.succAbove i' < k then α k ^ 2 - α (k.succAbove i') ^ 2 else 1) *
          ∏ j' ∈ Finset.Ioi i', (α (k.succAbove j') ^ 2 - α (k.succAbove i') ^ 2) := by
    intro i'
    have hmap :
        (Finset.Ioi (k.succAbove i')).erase k = (Finset.Ioi i').map k.succAboveEmb := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_Ioi, Finset.mem_map, Fin.coe_succAboveEmb]
      constructor
      · rintro ⟨hyk, hlt⟩
        rcases Fin.exists_succAbove_eq hyk with ⟨j', rfl⟩
        exact ⟨j', k.strictMono_succAbove.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j', hj', rfl⟩
        exact ⟨k.succAbove_ne j', k.strictMono_succAbove hj'⟩
    by_cases hlt : k.succAbove i' < k
    · rw [ite_eq_left hlt, ← Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr hlt), hmap,
        Finset.prod_map]
      simp only [Fin.coe_succAboveEmb]
    · have hknmem : k ∉ Finset.Ioi (k.succAbove i') := by simpa [Finset.mem_Ioi] using hlt
      rw [ite_eq_right hlt, one_mul, ← Finset.erase_eq_of_notMem hknmem, hmap, Finset.prod_map]
      simp only [Fin.coe_succAboveEmb]
  simp_rw [hrow, Finset.prod_mul_distrib, Function.comp_apply]
  have hIio :
      ∏ i' : Fin m, (if k.succAbove i' < k then α k ^ 2 - α (k.succAbove i') ^ 2 else 1) =
        ∏ i ∈ Finset.Iio k, (α k ^ 2 - α i ^ 2) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_nbij k.succAbove
      (fun _ hi' ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hi').2)
      (fun _ _ _ _ h ↦ k.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
    intro y hy
    have hyk : y < k := Finset.mem_Iio.mp hy
    rcases Fin.exists_succAbove_eq hyk.ne with ⟨i', rfl⟩
    exact ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk⟩, rfl⟩
  rw [hIio]
  ring

/-- Closed-form product formula for `polyMeanValueWeight α k` when `α : Fin (m + 1) → ℝ` is
strictly increasing and nonnegative. -/
theorem polyMeanValueWeight_eq_prod {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i) (k : Fin (m + 1)) :
    polyMeanValueWeight α k =
      (∏ i ∈ Finset.univ.erase k, α i ^ 2) /
        ((∏ i ∈ Finset.Iio k, (α k ^ 2 - α i ^ 2)) *
         (∏ j ∈ Finset.Ioi k, (α j ^ 2 - α k ^ 2))) := by
  have hsub_pos : 0 < (polyMeanValueMatrix (α ∘ k.succAbove)).det :=
    det_polyMeanValueMatrix_pos (hα.comp k.strictMono_succAbove) (fun i ↦ hα0 _)
  rw [polyMeanValueWeight_def, polyMeanValueMinor_eq_prod, det_polyMeanValueMatrix_eq_mul α k,
    prod_succAbove_eq_prod_erase (fun i ↦ α i ^ 2) k, mul_comm (∏ i ∈ Finset.univ.erase k, _)]
  exact mul_div_mul_left _ _ hsub_pos.ne'

/-- Closed-form signed product formula expressing $(-1)^k c_k$ as a product over $i \ne k$ for
strictly increasing nonnegative radii `α : Fin (m + 1) → ℝ`. -/
theorem sign_mul_polyMeanValueWeight_eq_prod {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i) (k : Fin (m + 1)) :
    (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k =
      ∏ i ∈ Finset.univ.erase k, (α i ^ 2 / (α i ^ 2 - α k ^ 2)) := by
  rw [polyMeanValueWeight_eq_prod hα hα0 k, Finset.prod_div_distrib]
  have hden :
      ∏ i ∈ Finset.univ.erase k, (α i ^ 2 - α k ^ 2) =
        (-1 : ℝ) ^ (k : ℕ) *
          ((∏ i ∈ Finset.Iio k, (α k ^ 2 - α i ^ 2)) *
           (∏ j ∈ Finset.Ioi k, (α j ^ 2 - α k ^ 2))) := by
    rw [erase_eq_Iio_disjUnion_Ioi k, Finset.prod_disjUnion, ← mul_assoc]
    congr 1
    calc
      ∏ i ∈ Finset.Iio k, (α i ^ 2 - α k ^ 2)
          = ∏ i ∈ Finset.Iio k, ((-1 : ℝ) * (α k ^ 2 - α i ^ 2)) :=
            Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = (-1 : ℝ) ^ (k : ℕ) * ∏ i ∈ Finset.Iio k, (α k ^ 2 - α i ^ 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  rw [hden]
  have hD_ne :
      (∏ i ∈ Finset.Iio k, (α k ^ 2 - α i ^ 2)) *
        (∏ j ∈ Finset.Ioi k, (α j ^ 2 - α k ^ 2)) ≠ 0 :=
    mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ hi ↦
        (sub_pos.mpr (sq_lt_sq_of_strictMono hα hα0 (Finset.mem_Iio.mp hi))).ne')
      (Finset.prod_ne_zero_iff.mpr fun _ hj ↦
        (sub_pos.mpr (sq_lt_sq_of_strictMono hα hα0 (Finset.mem_Ioi.mp hj))).ne')
  have hsq : (-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign_ne : (-1 : ℝ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_assoc', div_eq_div_iff hD_ne (mul_ne_zero hsign_ne hD_ne), mul_mul_mul_comm,
    hsq, one_mul]

/-! ### Exact Moment / Lagrange Identities and Biharmonic Formulas -/

private lemma sum_sign_mul_polyMeanValueWeight_mul_eval {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i)
    (p : Polynomial ℝ) (hp : p.degree < ((m + 1 : ℕ) : WithBot ℕ)) :
    ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * p.eval (α k ^ 2) =
      p.eval 0 := by
  let v : Fin (m + 1) → ℝ := fun i ↦ α i ^ 2
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (m + 1))) := by
    intro i _ j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (sq_lt_sq_of_strictMono hα hα0 hlt).ne
    · rfl
    · exact absurd hij.symm (sq_lt_sq_of_strictMono hα hα0 hgt).ne
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hp
  have hinterp := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv_inj hdeg)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
  rw [hinterp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm (p.eval (v k)),
    sign_mul_polyMeanValueWeight_eq_prod hα hα0 k]
  congr 1
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, zero_sub, v]
  rw [← div_eq_inv_mul, ← neg_sub (α i ^ 2) (α k ^ 2), neg_div_neg_eq]

/-- Exact moment identities: for strictly increasing nonnegative radii `α : Fin (m + 1) → ℝ`
and any $0 \le j \le m$, $\sum_k (-1)^k c_k \alpha_k^{2j} = \delta_{j,0}$. -/
theorem sum_sign_mul_polyMeanValueWeight_mul_pow {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i) {j : ℕ} (hj : j ≤ m) :
    ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * α k ^ (2 * j) =
      if j = 0 then 1 else 0 := by
  have hdeg : (Polynomial.X ^ j : Polynomial ℝ).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hj)
  have h := sum_sign_mul_polyMeanValueWeight_mul_eval hα hα0 (Polynomial.X ^ j) hdeg
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul, zero_pow_eq] using h

/-- Partition-of-unity identity: for strictly increasing nonnegative radii `α : Fin (m + 1) → ℝ`,
$\sum_k (-1)^k c_k = 1$. -/
theorem sum_sign_mul_polyMeanValueWeight {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i) :
    ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k = 1 := by
  simpa only [mul_zero, pow_zero, mul_one, ↓reduceIte] using
    sum_sign_mul_polyMeanValueWeight_mul_pow hα hα0 (Nat.zero_le m)

/-- Next-order moment identity: for strictly increasing nonnegative radii `α : Fin (m + 1) → ℝ`,
$\sum_k (-1)^k c_k \alpha_k^{2(m+1)} = (-1)^m \prod_k \alpha_k^2$. -/
theorem sum_sign_mul_polyMeanValueWeight_mul_pow_succ {m : ℕ} {α : Fin (m + 1) → ℝ}
    (hα : StrictMono α) (hα0 : ∀ i, 0 ≤ α i) :
    ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * α k ^ (2 * (m + 1)) =
      (-1 : ℝ) ^ m * ∏ k : Fin (m + 1), α k ^ 2 := by
  let q : Polynomial ℝ := ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (α i ^ 2))
  have hq_monic : q.Monic := Polynomial.monic_prod_X_sub_C (fun i ↦ α i ^ 2) Finset.univ
  have hq_natDeg : q.natDegree = m + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hq_deg : q.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, hq_natDeg]
  have hX_deg : (Polynomial.X ^ (m + 1) : Polynomial ℝ).degree = ((m + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_X_pow (m + 1)
  have hp_deg : (Polynomial.X ^ (m + 1) - q).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    have hsub := Polynomial.degree_sub_lt_left
      (p := (Polynomial.X ^ (m + 1) : Polynomial ℝ)) (q := q)
      (hX_deg.trans hq_deg.symm) (Polynomial.monic_X_pow (m + 1)).ne_zero
      (by rw [(Polynomial.monic_X_pow (m + 1)).leadingCoeff, hq_monic.leadingCoeff])
    rwa [hX_deg] at hsub
  have heval := sum_sign_mul_polyMeanValueWeight_mul_eval hα hα0 (Polynomial.X ^ (m + 1) - q) hp_deg
  have hq_zero : ∀ k : Fin (m + 1), q.eval (α k ^ 2) = 0 := fun k ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have hLHS :
      ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
        (Polynomial.X ^ (m + 1) - q).eval (α k ^ 2) =
      ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * α k ^ (2 * (m + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hq_zero k,
        sub_zero, ← pow_mul]
  rw [hLHS] at heval
  rw [heval]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (Nat.succ_ne_zero m), zero_sub, q, Polynomial.eval_prod, Polynomial.eval_C]
  calc
    -(∏ x : Fin (m + 1), -(α x ^ 2))
        = -(∏ x : Fin (m + 1), ((-1 : ℝ) * α x ^ 2)) := by
          congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring
    _ = -((-1 : ℝ) ^ (m + 1) * ∏ x : Fin (m + 1), α x ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (-1 : ℝ) ^ m * ∏ x : Fin (m + 1), α x ^ 2 := by rw [pow_succ]; ring

private lemma strictMono_fin2_pair {a : ℝ} (ha1 : a < 1) : StrictMono ![a, 1] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma nonneg_fin2_pair {a : ℝ} (ha : 0 < a) : ∀ i : Fin 2, 0 ≤ ![a, 1] i := by
  intro i; fin_cases i
  · exact ha.le
  · norm_num

/-- Explicit biharmonic (`Fin 2`) formula for the inner weight $c_0 = 1 / (1 - a^2)$ when
$0 < a < 1$. -/
theorem polyMeanValueWeight_fin2_zero {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    polyMeanValueWeight ![a, 1] 0 = 1 / (1 - a ^ 2) := by
  rw [polyMeanValueWeight_eq_prod (strictMono_fin2_pair ha1) (nonneg_fin2_pair ha) 0]
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hIio : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by decide
  rw [herase, hIio, hIoi]
  simp

/-- Explicit biharmonic (`Fin 2`) formula for the outer weight $c_1 = a^2 / (1 - a^2)$ when
$0 < a < 1$. -/
theorem polyMeanValueWeight_fin2_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    polyMeanValueWeight ![a, 1] 1 = a ^ 2 / (1 - a ^ 2) := by
  rw [polyMeanValueWeight_eq_prod (strictMono_fin2_pair ha1) (nonneg_fin2_pair ha) 1]
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
  have hIoi : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [herase, hIio, hIoi]
  simp

/-! ### Geometric-Progression Specialization -/

/-- The geometric radius sequence $\alpha_i = x^{m - i}$ on `Fin (m + 1)`. -/
def geomRadiusSeq (m : ℕ) (x : ℝ) (i : Fin (m + 1)) : ℝ :=
  x ^ (m - (i : ℕ))

/-- Definitional characterization of `geomRadiusSeq`. -/
lemma geomRadiusSeq_def (m : ℕ) (x : ℝ) (i : Fin (m + 1)) :
    geomRadiusSeq m x i = x ^ (m - (i : ℕ)) := rfl

@[simp, grind =]
lemma geomRadiusSeq_last (m : ℕ) (x : ℝ) :
    geomRadiusSeq m x (Fin.last m) = 1 := by
  simp [geomRadiusSeq_def]

/-- Positivity of `geomRadiusSeq m x i` when `0 < x`. -/
lemma geomRadiusSeq_pos {m : ℕ} {x : ℝ} (hx : 0 < x) (i : Fin (m + 1)) :
    0 < geomRadiusSeq m x i :=
  pow_pos hx _

/-- For `0 < x < 1`, the geometric radius sequence `geomRadiusSeq m x` is strictly increasing. -/
lemma strictMono_geomRadiusSeq {m : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    StrictMono (geomRadiusSeq m x) := by
  intro i j hij
  rw [geomRadiusSeq_def, geomRadiusSeq_def]
  exact pow_lt_pow_right_of_lt_one₀ hx0 hx1
    (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hij j.is_le) hij)

private lemma sum_Iio_two_mul_sub {m : ℕ} (k : Fin (m + 1)) :
    ∑ i ∈ Finset.Iio k, 2 * ((k : ℕ) - (i : ℕ)) = (k : ℕ) * ((k : ℕ) + 1) := by
  have hbij :
      ∑ i ∈ Finset.Iio k, 2 * ((k : ℕ) - (i : ℕ)) =
        ∑ r ∈ Finset.range (k : ℕ), 2 * ((k : ℕ) - r) := by
    refine Finset.sum_nbij (fun i ↦ (i : ℕ))
      (fun _ hi ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hi)))
      (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
    intro r hr
    have hrk : r < (k : ℕ) := Finset.mem_range.mp hr
    exact ⟨⟨r, Nat.lt_trans hrk k.isLt⟩, Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr hrk), rfl⟩
  rw [hbij]
  clear hbij
  generalize (k : ℕ) = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep :
        ∑ r ∈ Finset.range n, 2 * (n + 1 - r) =
          (∑ r ∈ Finset.range n, 2 * (n - r)) + ∑ _r ∈ Finset.range n, 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr ↦ by have := Finset.mem_range.mp hr; omega
    have hlast : 2 * (n + 1 - n) = 2 := by omega
    rw [hstep, ih, hlast, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

/-- Exact closed-form product formula for the polyharmonic solid mean-value weights associated
with the geometric radius sequence `geomRadiusSeq m x` for `0 < x < 1`. -/
theorem polyMeanValueWeight_geomRadiusSeq {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (k : Fin (m + 1)) :
    polyMeanValueWeight (geomRadiusSeq m x) k =
      x ^ ((k : ℕ) * ((k : ℕ) + 1)) /
        ((∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ))))) *
         (∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))))) := by
  rw [polyMeanValueWeight_eq_prod (strictMono_geomRadiusSeq hx0 hx1)
    (fun i ↦ (geomRadiusSeq_pos hx0 i).le) k, erase_eq_Iio_disjUnion_Ioi k, Finset.prod_disjUnion]
  have hsq : ∀ i : Fin (m + 1), geomRadiusSeq m x i ^ 2 = x ^ (2 * (m - (i : ℕ))) := fun i ↦ by
    rw [geomRadiusSeq_def, ← pow_mul, mul_comm]
  have hkm : (k : ℕ) ≤ m := Nat.le_of_lt_succ k.isLt
  have hnum_Iio :
      ∏ i ∈ Finset.Iio k, geomRadiusSeq m x i ^ 2 =
        x ^ ((k : ℕ) * ((k : ℕ) + 1)) * ∏ _i ∈ Finset.Iio k, x ^ (2 * (m - (k : ℕ))) := by
    calc
      ∏ i ∈ Finset.Iio k, geomRadiusSeq m x i ^ 2
          = ∏ i ∈ Finset.Iio k, (x ^ (2 * ((k : ℕ) - (i : ℕ))) * x ^ (2 * (m - (k : ℕ)))) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hik : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
            rw [hsq i, ← pow_add]; congr 1; omega
      _ = (∏ i ∈ Finset.Iio k, x ^ (2 * ((k : ℕ) - (i : ℕ)))) *
            ∏ _i ∈ Finset.Iio k, x ^ (2 * (m - (k : ℕ))) := Finset.prod_mul_distrib
      _ = x ^ ((k : ℕ) * ((k : ℕ) + 1)) * ∏ _i ∈ Finset.Iio k, x ^ (2 * (m - (k : ℕ))) := by
            rw [Finset.prod_pow_eq_pow_sum, sum_Iio_two_mul_sub]
  have hden_Iio :
      ∏ i ∈ Finset.Iio k, (geomRadiusSeq m x k ^ 2 - geomRadiusSeq m x i ^ 2) =
        (∏ _i ∈ Finset.Iio k, x ^ (2 * (m - (k : ℕ)))) *
          ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
    rw [hsq k, hsq i, mul_sub, mul_one, ← pow_add]; congr 2; omega
  have hden_Ioi :
      ∏ j ∈ Finset.Ioi k, (geomRadiusSeq m x j ^ 2 - geomRadiusSeq m x k ^ 2) =
        (∏ j ∈ Finset.Ioi k, geomRadiusSeq m x j ^ 2) *
          ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hkj : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    have hjm : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
    rw [hsq j, hsq k, mul_sub, mul_one, ← pow_add]; congr 2; omega
  rw [hnum_Iio, hden_Iio, hden_Ioi]
  set P₁ : ℝ := ∏ _i ∈ Finset.Iio k, x ^ (2 * (m - (k : ℕ)))
  set P₂ : ℝ := ∏ j ∈ Finset.Ioi k, geomRadiusSeq m x j ^ 2
  have hP : P₁ * P₂ ≠ 0 := mul_ne_zero (Finset.prod_pos fun _ _ ↦ pow_pos hx0 _).ne'
    (Finset.prod_pos fun j _ ↦ sq_pos_of_pos (geomRadiusSeq_pos hx0 j)).ne'
  have hnum_eq :
      x ^ ((k : ℕ) * ((k : ℕ) + 1)) * P₁ * P₂ = (P₁ * P₂) * x ^ ((k : ℕ) * ((k : ℕ) + 1)) := by
    ring
  have hden_eq :
      P₁ * (∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ))))) *
          (P₂ * ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ))))) =
        (P₁ * P₂) *
          ((∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ))))) *
           (∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))))) := by ring
  rw [hnum_eq, hden_eq]
  exact mul_div_mul_left _ _ hP

private lemma geom_denom_Iio_ge {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (k : Fin (m + 1)) :
    (1 - x ^ 2) ^ (k : ℕ) ≤ ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ)))) := by
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  calc
    (1 - x ^ 2) ^ (k : ℕ)
        = ∏ _i ∈ Finset.Iio k, (1 - x ^ 2) := by rw [Finset.prod_const, Fin.card_Iio]
    _ ≤ ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ)))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ h1mx2) fun i hi ↦ by
            have hik : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
            have hpow : x ^ (2 * ((k : ℕ) - (i : ℕ))) ≤ x ^ 2 :=
              pow_le_pow_of_le_one hx0.le hx1.le (by omega)
            linarith

private lemma geom_denom_Ioi_ge {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (k : Fin (m + 1)) :
    (1 - x ^ 2) ^ (m - (k : ℕ)) ≤ ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))) := by
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  calc
    (1 - x ^ 2) ^ (m - (k : ℕ))
        = ∏ _j ∈ Finset.Ioi k, (1 - x ^ 2) := by rw [Finset.prod_const, Fin.card_Ioi]; simp
    _ ≤ ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ h1mx2) fun j hj ↦ by
            have hkj : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
            have hpow : x ^ (2 * ((j : ℕ) - (k : ℕ))) ≤ x ^ 2 :=
              pow_le_pow_of_le_one hx0.le hx1.le (by omega)
            linarith

private lemma prod_lt_prod_of_exists_lt {ι : Type*} {s : Finset ι}
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  rcases hlt with ⟨a, ha, hlt_a⟩
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase s g ha]
  have hrest_pos : 0 < ∏ i ∈ s.erase a, f i :=
    Finset.prod_pos fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  have hrest_le : ∏ i ∈ s.erase a, f i ≤ ∏ i ∈ s.erase a, g i :=
    Finset.prod_le_prod₀ (fun i hi ↦ (hf i (Finset.mem_of_mem_erase hi)).le)
      (fun i hi ↦ hfg i (Finset.mem_of_mem_erase hi))
  exact (mul_lt_mul_of_pos_right hlt_a hrest_pos).trans_le
    (mul_le_mul_of_nonneg_left hrest_le ((hf a ha).trans hlt_a).le)

/-- Sharp upper bound for the geometric-progression mean-value weights: for `0 < x < 1`,
$c_k \le x^{k(k+1)} / (1 - x^2)^m$. -/
theorem polyMeanValueWeight_geomRadiusSeq_le {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (k : Fin (m + 1)) :
    polyMeanValueWeight (geomRadiusSeq m x) k ≤
      x ^ ((k : ℕ) * ((k : ℕ) + 1)) / (1 - x ^ 2) ^ m := by
  rw [polyMeanValueWeight_geomRadiusSeq hx0 hx1 k]
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hpow_m : (1 - x ^ 2) ^ m = (1 - x ^ 2) ^ (k : ℕ) * (1 - x ^ 2) ^ (m - (k : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
  have hden :
      (1 - x ^ 2) ^ m ≤
        (∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ))))) *
          (∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ))))) := by
    rw [hpow_m]
    exact mul_le_mul (geom_denom_Iio_ge hx0 hx1 k) (geom_denom_Ioi_ge hx0 hx1 k)
      (pow_nonneg h1mx2.le _) (le_trans (pow_nonneg h1mx2.le _) (geom_denom_Iio_ge hx0 hx1 k))
  exact div_le_div_of_nonneg_left (pow_nonneg hx0.le _) (pow_pos h1mx2 m) hden

/-- Exact characterization of strict inequality in `polyMeanValueWeight_geomRadiusSeq_le`:
for `0 < x < 1`, strict inequality holds if and only if $k \ge 2$ or $k + 2 \le m$. -/
theorem polyMeanValueWeight_geomRadiusSeq_lt_iff {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (k : Fin (m + 1)) :
    polyMeanValueWeight (geomRadiusSeq m x) k <
      x ^ ((k : ℕ) * ((k : ℕ) + 1)) / (1 - x ^ 2) ^ m ↔
      2 ≤ (k : ℕ) ∨ (k : ℕ) + 2 ≤ m := by
  rw [polyMeanValueWeight_geomRadiusSeq hx0 hx1 k]
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hIio_le := geom_denom_Iio_ge hx0 hx1 k
  have hIoi_le := geom_denom_Ioi_ge hx0 hx1 k
  have hIio_pos : 0 < ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ)))) :=
    lt_of_lt_of_le (pow_pos h1mx2 _) hIio_le
  have hIoi_pos : 0 < ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))) :=
    lt_of_lt_of_le (pow_pos h1mx2 _) hIoi_le
  have hpow_m : (1 - x ^ 2) ^ m = (1 - x ^ 2) ^ (k : ℕ) * (1 - x ^ 2) ^ (m - (k : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
  rw [div_lt_div_iff₀ (mul_pos hIio_pos hIoi_pos) (pow_pos h1mx2 m),
    mul_lt_mul_iff_right₀ (pow_pos hx0 _)]
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hk2, hkm2⟩
    have hIio_eq :
        ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ)))) = (1 - x ^ 2) ^ (k : ℕ) := by
      calc
        ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ))))
            = ∏ _i ∈ Finset.Iio k, (1 - x ^ 2) := by
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hik : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
              have hsub : 2 * ((k : ℕ) - (i : ℕ)) = 2 := by omega
              rw [hsub]
        _ = (1 - x ^ 2) ^ (k : ℕ) := by rw [Finset.prod_const, Fin.card_Iio]
    have hIoi_eq :
        ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))) =
          (1 - x ^ 2) ^ (m - (k : ℕ)) := by
      calc
        ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ))))
            = ∏ _j ∈ Finset.Ioi k, (1 - x ^ 2) := by
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hkj : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
              have hjm : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
              have hsub : 2 * ((j : ℕ) - (k : ℕ)) = 2 := by omega
              rw [hsub]
        _ = (1 - x ^ 2) ^ (m - (k : ℕ)) := by rw [Finset.prod_const, Fin.card_Ioi]; simp
    rw [hIio_eq, hIoi_eq, ← hpow_m] at hlt
    exact lt_irrefl _ hlt
  · rintro (hk2 | hkm2)
    · have hIio_lt :
          (1 - x ^ 2) ^ (k : ℕ) < ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ)))) := by
        calc
          (1 - x ^ 2) ^ (k : ℕ) = ∏ _i ∈ Finset.Iio k, (1 - x ^ 2) := by
            rw [Finset.prod_const, Fin.card_Iio]
          _ < ∏ i ∈ Finset.Iio k, (1 - x ^ (2 * ((k : ℕ) - (i : ℕ)))) := by
            refine prod_lt_prod_of_exists_lt (fun _ _ ↦ h1mx2) (fun i hi ↦ ?_) ⟨0, ?_, ?_⟩
            · have hik : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
              linarith [pow_le_pow_of_le_one hx0.le hx1.le
                (show 2 ≤ 2 * ((k : ℕ) - (i : ℕ)) by omega)]
            · exact Finset.mem_Iio.mpr (Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega))
            · linarith [pow_lt_pow_right_of_lt_one₀ hx0 hx1
                (show 2 < 2 * ((k : ℕ) - ((0 : Fin (m + 1)) : ℕ)) by simp; omega)]
      rw [hpow_m]
      exact (mul_lt_mul_of_pos_right hIio_lt (pow_pos h1mx2 _)).trans_le
        (mul_le_mul_of_nonneg_left hIoi_le hIio_pos.le)
    · have hIoi_lt :
          (1 - x ^ 2) ^ (m - (k : ℕ)) <
            ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))) := by
        calc
          (1 - x ^ 2) ^ (m - (k : ℕ)) = ∏ _j ∈ Finset.Ioi k, (1 - x ^ 2) := by
            rw [Finset.prod_const, Fin.card_Ioi]; simp
          _ < ∏ j ∈ Finset.Ioi k, (1 - x ^ (2 * ((j : ℕ) - (k : ℕ)))) := by
            refine prod_lt_prod_of_exists_lt (fun _ _ ↦ h1mx2) (fun j hj ↦ ?_)
              ⟨Fin.last m, ?_, ?_⟩
            · have hkj : (k : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
              linarith [pow_le_pow_of_le_one hx0.le hx1.le
                (show 2 ≤ 2 * ((j : ℕ) - (k : ℕ)) by omega)]
            · exact Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by simp only [Fin.val_last]; omega))
            · linarith [pow_lt_pow_right_of_lt_one₀ hx0 hx1
                (show 2 < 2 * (((Fin.last m : Fin (m + 1)) : ℕ) - (k : ℕ)) by simp; omega)]
      rw [hpow_m]
      exact (mul_le_mul_of_nonneg_right hIio_le (pow_pos h1mx2 _).le).trans_lt
        (mul_lt_mul_of_pos_left hIoi_lt hIio_pos)

/-- Lower bound $1 \le c_0$ for the innermost geometric-progression weight when `0 < x < 1`. -/
theorem one_le_polyMeanValueWeight_geomRadiusSeq_zero {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    1 ≤ polyMeanValueWeight (geomRadiusSeq m x) 0 := by
  rw [polyMeanValueWeight_geomRadiusSeq hx0 hx1 0]
  have hIio : Finset.Iio (0 : Fin (m + 1)) = ∅ := by ext i; simp [Finset.mem_Iio]
  simp only [Fin.val_zero, zero_mul, pow_zero, hIio, Finset.prod_empty, one_mul, Nat.sub_zero]
  have hmem_pos : ∀ j ∈ Finset.Ioi (0 : Fin (m + 1)), 0 < 1 - x ^ (2 * (j : ℕ)) := fun j hj ↦ by
    have hj0 : 0 < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    linarith [pow_lt_one₀ hx0.le hx1 (show 2 * (j : ℕ) ≠ 0 by omega)]
  rw [one_le_div (Finset.prod_pos hmem_pos)]
  exact Finset.prod_le_one₀ (fun j hj ↦ (hmem_pos j hj).le)
    (fun j _ ↦ by linarith [pow_nonneg hx0.le (2 * (j : ℕ))])

/-- Uniform exponential bound $c_k \le 2^m x^{k(k+1)}$ for the geometric-progression weights
when $0 < x \le 1 / 4$. -/
theorem polyMeanValueWeight_geomRadiusSeq_le_two_pow {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) (k : Fin (m + 1)) :
    polyMeanValueWeight (geomRadiusSeq m x) k ≤
      2 ^ m * x ^ ((k : ℕ) * ((k : ℕ) + 1)) := by
  have hxlt : x < 1 := by linarith
  refine (polyMeanValueWeight_geomRadiusSeq_le hx0 hxlt k).trans ?_
  have hhalf : (1 / 2 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
  have hpow_ge : (1 / 2 : ℝ) ^ m ≤ (1 - x ^ 2) ^ m := by gcongr
  calc
    x ^ ((k : ℕ) * ((k : ℕ) + 1)) / (1 - x ^ 2) ^ m
        ≤ x ^ ((k : ℕ) * ((k : ℕ) + 1)) / (1 / 2 : ℝ) ^ m :=
          div_le_div_of_nonneg_left (pow_nonneg hx0.le _) (by positivity) hpow_ge
    _ = 2 ^ m * x ^ ((k : ℕ) * ((k : ℕ) + 1)) := by
          rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

/-- For sufficiently small $x \in (0, 1/4]$ satisfying $m \cdot 2^m \cdot x < 1$, the first-moment
alternating sum $\sum_k (-1)^k c_k \alpha_k$ for the geometric radius sequence is strictly
positive. -/
theorem sum_sign_mul_polyMeanValueWeight_geomRadiusSeq_mul_self_pos {m : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) (hx2 : (m : ℝ) * 2 ^ m * x < 1) :
    0 < ∑ k : Fin (m + 1),
      (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight (geomRadiusSeq m x) k * geomRadiusSeq m x k := by
  have hxlt : x < 1 := by linarith
  rw [Fin.sum_univ_succ]
  have h0 :
      x ^ m ≤ (-1 : ℝ) ^ ((0 : Fin (m + 1)) : ℕ) * polyMeanValueWeight (geomRadiusSeq m x) 0 *
        geomRadiusSeq m x 0 := by
    simp only [Fin.val_zero, pow_zero, one_mul, geomRadiusSeq_def, Nat.sub_zero]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_polyMeanValueWeight_geomRadiusSeq_zero hx0 hxlt) (pow_nonneg hx0.le m)
  have htail :
      -((m : ℝ) * 2 ^ m * x * x ^ m) ≤
        ∑ j : Fin m, (-1 : ℝ) ^ ((j.succ : Fin (m + 1)) : ℕ) *
          polyMeanValueWeight (geomRadiusSeq m x) j.succ * geomRadiusSeq m x j.succ := by
    have hterm : ∀ j : Fin m,
        -(2 ^ m * x ^ (m + 1)) ≤
          (-1 : ℝ) ^ ((j.succ : Fin (m + 1)) : ℕ) *
            polyMeanValueWeight (geomRadiusSeq m x) j.succ * geomRadiusSeq m x j.succ := by
      intro j
      have hw_pos : 0 < polyMeanValueWeight (geomRadiusSeq m x) j.succ :=
        polyMeanValueWeight_pos (strictMono_geomRadiusSeq hx0 hxlt) (geomRadiusSeq_pos hx0) j.succ
      have hr_pos : 0 < geomRadiusSeq m x j.succ := geomRadiusSeq_pos hx0 j.succ
      have hsign : (-1 : ℝ) ≤ (-1 : ℝ) ^ ((j.succ : Fin (m + 1)) : ℕ) := by
        rcases neg_one_pow_eq_or ℝ ((j.succ : Fin (m + 1)) : ℕ) with h | h <;> linarith
      have h1 : -(polyMeanValueWeight (geomRadiusSeq m x) j.succ * geomRadiusSeq m x j.succ) ≤
          (-1 : ℝ) ^ ((j.succ : Fin (m + 1)) : ℕ) *
            polyMeanValueWeight (geomRadiusSeq m x) j.succ * geomRadiusSeq m x j.succ := by
        have hmul := mul_le_mul_of_nonneg_right hsign (mul_pos hw_pos hr_pos).le
        linarith
      have h2 :
          polyMeanValueWeight (geomRadiusSeq m x) j.succ * geomRadiusSeq m x j.succ ≤
            2 ^ m * x ^ (m + 1) := by
        calc
          polyMeanValueWeight (geomRadiusSeq m x) j.succ * geomRadiusSeq m x j.succ
              ≤ (2 ^ m * x ^ (((j.succ : Fin (m + 1)) : ℕ) *
                  (((j.succ : Fin (m + 1)) : ℕ) + 1))) *
                x ^ (m - ((j.succ : Fin (m + 1)) : ℕ)) := by
                rw [geomRadiusSeq_def]
                exact mul_le_mul_of_nonneg_right
                  (polyMeanValueWeight_geomRadiusSeq_le_two_pow hx0 hx1 j.succ)
                  (pow_nonneg hx0.le _)
          _ = 2 ^ m * x ^ ((((j.succ : Fin (m + 1)) : ℕ) *
                (((j.succ : Fin (m + 1)) : ℕ) + 1)) + (m - ((j.succ : Fin (m + 1)) : ℕ))) := by
                rw [mul_assoc, ← pow_add]
          _ ≤ 2 ^ m * x ^ (m + 1) := by
                refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hxlt.le ?_)
                  (by positivity)
                have hjm : (j : ℕ) + 1 ≤ m := j.isLt
                have hsq : 1 ≤ ((j : ℕ) + 1) * ((j : ℕ) + 1) := by nlinarith
                have hmul : ((j : ℕ) + 1) * ((j : ℕ) + 1 + 1) =
                    ((j : ℕ) + 1) * ((j : ℕ) + 1) + ((j : ℕ) + 1) := by ring
                simp only [Fin.val_succ]
                omega
      linarith
    calc
      -((m : ℝ) * 2 ^ m * x * x ^ m)
          = ∑ _j : Fin m, -(2 ^ m * x ^ (m + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
            ring
      _ ≤ ∑ j : Fin m, (-1 : ℝ) ^ ((j.succ : Fin (m + 1)) : ℕ) *
            polyMeanValueWeight (geomRadiusSeq m x) j.succ * geomRadiusSeq m x j.succ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
  have hmain : 0 < (1 - (m : ℝ) * 2 ^ m * x) * x ^ m :=
    mul_pos (sub_pos.mpr hx2) (pow_pos hx0 m)
  linarith

/-- For every `m : ℕ` and every `ε > 0`, there exists `x ∈ Set.Ioo 0 ε` for which the
first-moment alternating sum $\sum_k (-1)^k c_k \alpha_k$ of the geometric radius sequence is
nonzero. -/
theorem exists_sum_sign_mul_polyMeanValueWeight_geomRadiusSeq_mul_self_ne_zero
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo 0 ε,
      ∑ k : Fin (m + 1),
        (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight (geomRadiusSeq m x) k *
          geomRadiusSeq m x k ≠ 0 := by
  let δ : ℝ := 1 / (4 * ((m : ℝ) + 1) * 2 ^ m)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨min (ε / 2) δ, ⟨lt_min (half_pos hε) hδ_pos, lt_of_le_of_lt (min_le_left _ _)
    (half_lt_self hε)⟩, ?_⟩
  have hx0 : 0 < min (ε / 2) δ := lt_min (half_pos hε) hδ_pos
  have hx1 : min (ε / 2) δ ≤ 1 / 4 := by
    refine (min_le_right _ _).trans ?_
    have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hx2 : (m : ℝ) * 2 ^ m * min (ε / 2) δ < 1 := by
    calc
      (m : ℝ) * 2 ^ m * min (ε / 2) δ
          ≤ (m : ℝ) * 2 ^ m * δ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (m : ℝ) / (4 * ((m : ℝ) + 1)) := by dsimp only [δ]; field_simp
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (sum_sign_mul_polyMeanValueWeight_geomRadiusSeq_mul_self_pos hx0 hx1 hx2).ne'

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Concrete biharmonic (`m = 1`, `x = 1 / 2`) witness showing equality with the denominator upper
bound: $c_0 = 4 / 3 = (1/2)^0 / (1 - (1/2)^2)^1$. -/
theorem polyMeanValueWeight_geomRadiusSeq_one_half_zero :
    polyMeanValueWeight (geomRadiusSeq 1 (1 / 2)) 0 = 4 / 3 := by
  rw [polyMeanValueWeight_geomRadiusSeq (by norm_num) (by norm_num) (0 : Fin 2)]
  have hIio : Finset.Iio (0 : Fin 2) = ∅ := by decide
  have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by decide
  rw [hIio, hIoi]; norm_num

/-- Concrete `m = 2`, `x = 1 / 2` exact evaluation at `k = 0`: $c_0 = 64 / 45$. -/
theorem polyMeanValueWeight_geomRadiusSeq_two_half_zero :
    polyMeanValueWeight (geomRadiusSeq 2 (1 / 2)) 0 = 64 / 45 := by
  rw [polyMeanValueWeight_geomRadiusSeq (by norm_num) (by norm_num) (0 : Fin 3)]
  have hIio : Finset.Iio (0 : Fin 3) = ∅ := by decide
  have hIoi : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  rw [hIio, hIoi]; norm_num

/-- Sharpness witness for `m = 2`, `x = 1 / 2`, `k = 0`: strict inequality holds in
`polyMeanValueWeight_geomRadiusSeq_le`. -/
theorem polyMeanValueWeight_geomRadiusSeq_two_half_zero_lt :
    polyMeanValueWeight (geomRadiusSeq 2 (1 / 2)) 0 <
      (1 / 2 : ℝ) ^ (((0 : Fin 3) : ℕ) * (((0 : Fin 3) : ℕ) + 1)) / (1 - (1 / 2 : ℝ) ^ 2) ^ 2 := by
  rw [polyMeanValueWeight_geomRadiusSeq_two_half_zero]; norm_num

/-- Concrete `m = 2`, `x = 1 / 2` exact evaluation at `k = 1`: $c_1 = 4 / 9$. -/
theorem polyMeanValueWeight_geomRadiusSeq_two_half_one :
    polyMeanValueWeight (geomRadiusSeq 2 (1 / 2)) 1 = 4 / 9 := by
  rw [polyMeanValueWeight_geomRadiusSeq (by norm_num) (by norm_num) (1 : Fin 3)]
  have hIio : Finset.Iio (1 : Fin 3) = {0} := by decide
  have hIoi : Finset.Ioi (1 : Fin 3) = {2} := by decide
  rw [hIio, hIoi]; norm_num

/-- Sharpness witness for `m = 2`, `x = 1 / 2`, `k = 1`: equality holds in
`polyMeanValueWeight_geomRadiusSeq_le`. -/
theorem polyMeanValueWeight_geomRadiusSeq_two_half_one_eq :
    polyMeanValueWeight (geomRadiusSeq 2 (1 / 2)) 1 =
      (1 / 2 : ℝ) ^ (((1 : Fin 3) : ℕ) * (((1 : Fin 3) : ℕ) + 1)) / (1 - (1 / 2 : ℝ) ^ 2) ^ 2 := by
  rw [polyMeanValueWeight_geomRadiusSeq_two_half_one]; norm_num

end InnerProductSpace
