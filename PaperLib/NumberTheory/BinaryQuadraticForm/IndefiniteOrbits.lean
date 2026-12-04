module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.QuadraticOrder.NormOne

import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Norm-One Automorphs and Fundamental-Domain Orbit Bounds for Indefinite Binary Quadratic Forms

This module develops the norm-one automorph matrix action of the quadratic order of discriminant
`Δ = f.discrim` on integral binary quadratic forms `f : BinaryQuadraticForm ℤ`, its bridge to
`TauCeti.QuadraticOrder`, its real module and order embeddings, the integer-power `SL(2, ℤ)`
orbit action `automorphZPow`, the fundamental-domain orbit-representative bound for indefinite
representations `f.eval x y = m`, square completion, and the pure-integer squared-bound corollary
for diagonal Pell equations `a * x ^ 2 - y ^ 2 = m`.

## Main declarations

* `BinaryQuadraticForm.rowMulMat`, `BinaryQuadraticForm.rowMulMat_mul`:
  right row-vector action of `Matrix (Fin 2) (Fin 2) ℤ` on `ℤ × ℤ`.
* `BinaryQuadraticForm.automorphMatrix`,
  `BinaryQuadraticForm.det_automorphMatrix_of_emod_four_eq_zero`,
  `BinaryQuadraticForm.det_automorphMatrix_of_emod_four_eq_one`,
  `BinaryQuadraticForm.automorphMatrix_one_zero`,
  `BinaryQuadraticForm.automorphStep`, `BinaryQuadraticForm.eval_automorphStep`:
  the `2 × 2` integral automorph matrix representing multiplication by `u + v * ρ_Δ` on the form
  module, its determinant formulas, and evaluation scaling by `det`.
* `BinaryQuadraticForm.automorphOrderElem`,
  `BinaryQuadraticForm.norm_automorphOrderElem`,
  `BinaryQuadraticForm.algebraNorm_equivToSubalgebra_automorphOrderElem`,
  `BinaryQuadraticForm.automorphOrderElem_mem_unitary_iff`:
  identification of `(automorphMatrix f u v).det` with the quadratic and algebra norms in
  `TauCeti.QuadraticOrder`.
* `BinaryQuadraticForm.formEmbed`, `BinaryQuadraticForm.formEmbedConj`,
  `BinaryQuadraticForm.orderEmbed`, `BinaryQuadraticForm.orderEmbedConj`,
  `BinaryQuadraticForm.formEmbed_mul_formEmbedConj`,
  `BinaryQuadraticForm.formEmbed_sub_formEmbedConj`,
  `BinaryQuadraticForm.formEmbed_automorphStep`,
  `BinaryQuadraticForm.formEmbedConj_automorphStep`,
  `BinaryQuadraticForm.orderEmbed_mul_orderEmbedConj`:
  real module and order embeddings and their multiplicative compatibility with `automorphStep`.
* `BinaryQuadraticForm.automorphSL`, `BinaryQuadraticForm.automorphZPow`,
  `BinaryQuadraticForm.eval_automorphZPow`,
  `BinaryQuadraticForm.formEmbed_automorphZPow`,
  `BinaryQuadraticForm.formEmbedConj_automorphZPow`:
  integer-power norm-one automorph orbit action preserving `f.eval` and scaling the embeddings by
  `τ ^ k` and `τ ^ (-k)`.
* `BinaryQuadraticForm.exists_orbit_rep_of_eval_eq`,
  `BinaryQuadraticForm.exists_orbit_rep_sq_bound_of_eval_eq`:
  existence of a fundamental-domain orbit representative `(x₀, y₀)` with `0 ≤ y₀` satisfying both
  the exact real bound and the pure-integer trace-squared bound.
* `BinaryQuadraticForm.four_mul_a_mul_eval_eq_sq_sub`,
  `BinaryQuadraticForm.eval_eq_iff_sq_eq_of_ne_zero`:
  exact square-completion identities.
* `BinaryQuadraticForm.exists_diag_pell_orbit_rep`:
  diagonal Pell orbit-representative theorem for `a * x ^ 2 - y ^ 2 = m`, supplying both
  `2 * y₀ ^ 2 ≤ m * (u - 1)` (for `m > 0`), `2 * y₀ ^ 2 ≤ (-m) * (u + 1)` (for `m < 0`), and the
  real bounds.
-/

public section

open Matrix
open scoped MatrixGroups

namespace BinaryQuadraticForm

open TauCeti
open TauCeti.BinaryQuadraticForm (discrim_def eval_def eval_mk)

/-! ### Right row-vector matrix action -/

section RowMulMat

/-- Right multiplication of a row vector `p = (x, y) : ℤ × ℤ` by a `2 × 2` integer matrix `M`,
yielding `(x * M 0 0 + y * M 1 0, x * M 0 1 + y * M 1 1)`. -/
def rowMulMat (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * M 0 0 + p.2 * M 1 0, p.1 * M 0 1 + p.2 * M 1 1)

/-- Definitional formula for `rowMulMat`. -/
theorem rowMulMat_def (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    rowMulMat M p = (p.1 * M 0 0 + p.2 * M 1 0, p.1 * M 0 1 + p.2 * M 1 1) := by rfl

/-- First coordinate of `rowMulMat M p`. -/
@[simp, grind =]
theorem rowMulMat_fst (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    (rowMulMat M p).1 = p.1 * M 0 0 + p.2 * M 1 0 := by rfl

/-- Second coordinate of `rowMulMat M p`. -/
@[simp, grind =]
theorem rowMulMat_snd (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    (rowMulMat M p).2 = p.1 * M 0 1 + p.2 * M 1 1 := by rfl

/-- The `2 × 2` identity matrix acts trivially under `rowMulMat`. -/
@[simp, grind =]
theorem rowMulMat_one (p : ℤ × ℤ) :
    rowMulMat (1 : Matrix (Fin 2) (Fin 2) ℤ) p = p := by
  ext <;> simp [rowMulMat_def]

/-- Right-action associativity `rowMulMat (M * N) p = rowMulMat N (rowMulMat M p)`. -/
theorem rowMulMat_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    rowMulMat (M * N) p = rowMulMat N (rowMulMat M p) := by
  ext <;> simp only [rowMulMat_fst, rowMulMat_snd, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Negating the row vector negates `rowMulMat M p`. -/
@[simp, grind =]
theorem rowMulMat_neg (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    rowMulMat M (-p) = -rowMulMat M p := by
  ext <;> simp only [rowMulMat_fst, rowMulMat_snd, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- Negating the matrix negates `rowMulMat M p`. -/
@[simp, grind =]
theorem rowMulMat_neg_matrix (M : Matrix (Fin 2) (Fin 2) ℤ) (p : ℤ × ℤ) :
    rowMulMat (-M) p = -rowMulMat M p := by
  ext <;> simp only [rowMulMat_fst, rowMulMat_snd, Matrix.neg_apply, Prod.fst_neg,
    Prod.snd_neg] <;> ring

/-- Integer scalar multiplication on `ℤ × ℤ` commutes with `rowMulMat M`. -/
@[grind =]
theorem rowMulMat_smul (M : Matrix (Fin 2) (Fin 2) ℤ) (s : ℤ) (p : ℤ × ℤ) :
    rowMulMat M (s • p) = s • rowMulMat M p := by
  ext <;> simp only [rowMulMat_fst, rowMulMat_snd, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-- Coordinatewise scaling `(s * x, s * y)` factors out of `rowMulMat M`. -/
theorem rowMulMat_pair_mul (M : Matrix (Fin 2) (Fin 2) ℤ) (s x y : ℤ) :
    rowMulMat M (s * x, s * y) =
      (s * (rowMulMat M (x, y)).1, s * (rowMulMat M (x, y)).2) := by
  ext <;> simp only [rowMulMat_fst, rowMulMat_snd] <;> ring

end RowMulMat

/-! ### Quadratic-order automorph matrix, evaluation scaling, and norm bridge -/

section AutomorphMatrix

private theorem two_mul_ediv_two_of_discrim_emod_four_eq_zero {f : BinaryQuadraticForm ℤ}
    (h0 : f.discrim % 4 = 0) : 2 * (f.b / 2) = f.b := by
  have hb : f.b % 2 = 0 := by
    simpa only [discrim_def, Int.discrim_emod_four] using h0
  omega

private theorem two_mul_one_sub_ediv_two_of_discrim_emod_four_eq_one {f : BinaryQuadraticForm ℤ}
    (h1 : f.discrim % 4 = 1) : 2 * ((1 - f.b) / 2) = 1 - f.b := by
  have hb : f.b % 2 = 1 := by
    simpa only [discrim_def, Int.discrim_emod_four] using h1
  omega

private theorem two_mul_one_add_ediv_two_of_discrim_emod_four_eq_one {f : BinaryQuadraticForm ℤ}
    (h1 : f.discrim % 4 = 1) : 2 * ((1 + f.b) / 2) = 1 + f.b := by
  have hsub := two_mul_one_sub_ediv_two_of_discrim_emod_four_eq_one h1
  omega

/-- The `2 × 2` integral automorph matrix attached to an integral binary quadratic form `f` and
coordinates `(u, v) : ℤ × ℤ`, representing multiplication by `u + v * ρ_Δ` on the form module
`{x * f.a + y * (f.b + √Δ) / 2 : x, y ∈ ℤ}`, where `Δ = f.discrim` and `ρ_Δ = √Δ / 2` if
`Δ % 4 = 0`, `ρ_Δ = (1 + √Δ) / 2` if `Δ % 4 = 1`. -/
def automorphMatrix (f : BinaryQuadraticForm ℤ) (u v : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if f.discrim % 4 = 0 then
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => u - f.b / 2 * v
      | 0, 1 => f.a * v
      | 1, 0 => -f.c * v
      | 1, 1 => u + f.b / 2 * v
  else
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => u + (1 - f.b) / 2 * v
      | 0, 1 => f.a * v
      | 1, 0 => -f.c * v
      | 1, 1 => u + (1 + f.b) / 2 * v

/-- Definitional formula for `automorphMatrix`. -/
theorem automorphMatrix_def (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    automorphMatrix f u v =
      if f.discrim % 4 = 0 then
        Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => u - f.b / 2 * v
          | 0, 1 => f.a * v
          | 1, 0 => -f.c * v
          | 1, 1 => u + f.b / 2 * v
      else
        Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => u + (1 - f.b) / 2 * v
          | 0, 1 => f.a * v
          | 1, 0 => -f.c * v
          | 1, 1 => u + (1 + f.b) / 2 * v := by rfl

/-- The `(0, 1)` entry of `automorphMatrix f u v` equals `f.a * v` in both parity branches. -/
@[simp, grind =]
theorem automorphMatrix_apply_zero_one (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    automorphMatrix f u v 0 1 = f.a * v := by
  rw [automorphMatrix_def]
  split_ifs <;> rfl

/-- The `(1, 0)` entry of `automorphMatrix f u v` equals `-f.c * v` in both parity branches. -/
@[simp, grind =]
theorem automorphMatrix_apply_one_zero (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    automorphMatrix f u v 1 0 = -f.c * v := by
  rw [automorphMatrix_def]
  split_ifs <;> rfl

/-- When `f.discrim % 4 = 0`, the `(0, 0)` entry of `automorphMatrix f u v` is
`u - f.b / 2 * v`. -/
@[simp]
theorem automorphMatrix_apply_zero_zero_of_emod_four_eq_zero {f : BinaryQuadraticForm ℤ}
    (h0 : f.discrim % 4 = 0) (u v : ℤ) :
    automorphMatrix f u v 0 0 = u - f.b / 2 * v := by
  rw [automorphMatrix_def, ite_eq_left h0]
  rfl

/-- When `f.discrim % 4 = 0`, the `(1, 1)` entry of `automorphMatrix f u v` is
`u + f.b / 2 * v`. -/
@[simp]
theorem automorphMatrix_apply_one_one_of_emod_four_eq_zero {f : BinaryQuadraticForm ℤ}
    (h0 : f.discrim % 4 = 0) (u v : ℤ) :
    automorphMatrix f u v 1 1 = u + f.b / 2 * v := by
  rw [automorphMatrix_def, ite_eq_left h0]
  rfl

/-- When `f.discrim % 4 = 1`, the `(0, 0)` entry of `automorphMatrix f u v` is
`u + (1 - f.b) / 2 * v`. -/
@[simp]
theorem automorphMatrix_apply_zero_zero_of_emod_four_eq_one {f : BinaryQuadraticForm ℤ}
    (h1 : f.discrim % 4 = 1) (u v : ℤ) :
    automorphMatrix f u v 0 0 = u + (1 - f.b) / 2 * v := by
  have hne : f.discrim % 4 ≠ 0 := by omega
  rw [automorphMatrix_def, ite_eq_right hne]
  rfl

/-- When `f.discrim % 4 = 1`, the `(1, 1)` entry of `automorphMatrix f u v` is
`u + (1 + f.b) / 2 * v`. -/
@[simp]
theorem automorphMatrix_apply_one_one_of_emod_four_eq_one {f : BinaryQuadraticForm ℤ}
    (h1 : f.discrim % 4 = 1) (u v : ℤ) :
    automorphMatrix f u v 1 1 = u + (1 + f.b) / 2 * v := by
  have hne : f.discrim % 4 ≠ 0 := by omega
  rw [automorphMatrix_def, ite_eq_right hne]
  rfl

/-- At `(u, v) = (1, 0)`, `automorphMatrix f 1 0` is the `2 × 2` identity matrix. -/
@[simp, grind =]
theorem automorphMatrix_one_zero (f : BinaryQuadraticForm ℤ) :
    automorphMatrix f 1 0 = 1 := by
  ext i j
  rcases f.discrim_emod_four_eq_zero_or_one with h0 | h1
  · fin_cases i <;> fin_cases j <;> simp [h0]
  · fin_cases i <;> fin_cases j <;> simp [h1]

/-- When `f.discrim % 4 = 0`, the determinant of `automorphMatrix f u v` is
`u ^ 2 - (f.discrim / 4) * v ^ 2`. -/
theorem det_automorphMatrix_of_emod_four_eq_zero {f : BinaryQuadraticForm ℤ}
    (h0 : f.discrim % 4 = 0) (u v : ℤ) :
    (automorphMatrix f u v).det = u ^ 2 - f.discrim / 4 * v ^ 2 := by
  have hb := two_mul_ediv_two_of_discrim_emod_four_eq_zero h0
  set r := f.b / 2
  have hb' : f.b = 2 * r := hb.symm
  have hΔ : 4 * (f.discrim / 4) = f.b ^ 2 - 4 * f.a * f.c := by
    have hdiv : 4 * (f.discrim / 4) = f.discrim := by omega
    rw [hdiv, discrim_def, _root_.discrim]
  have hq : f.discrim / 4 = r ^ 2 - f.a * f.c := by
    have h4 : 4 * (f.discrim / 4) = 4 * (r ^ 2 - f.a * f.c) := by
      rw [hΔ, hb']
      ring
    omega
  rw [Matrix.det_fin_two, automorphMatrix_apply_zero_zero_of_emod_four_eq_zero h0,
    automorphMatrix_apply_one_one_of_emod_four_eq_zero h0, automorphMatrix_apply_zero_one,
    automorphMatrix_apply_one_zero, hq]
  ring

/-- When `f.discrim % 4 = 1`, the determinant of `automorphMatrix f u v` is
`u ^ 2 + u * v + ((1 - f.discrim) / 4) * v ^ 2`. -/
theorem det_automorphMatrix_of_emod_four_eq_one {f : BinaryQuadraticForm ℤ}
    (h1 : f.discrim % 4 = 1) (u v : ℤ) :
    (automorphMatrix f u v).det = u ^ 2 + u * v + (1 - f.discrim) / 4 * v ^ 2 := by
  have hsub := two_mul_one_sub_ediv_two_of_discrim_emod_four_eq_one h1
  have hadd := two_mul_one_add_ediv_two_of_discrim_emod_four_eq_one h1
  set r₀ := (1 - f.b) / 2
  set r₁ := (1 + f.b) / 2
  have hsum : r₀ + r₁ = 1 := by omega
  have hq : (1 - f.discrim) / 4 = r₀ * r₁ + f.a * f.c := by
    have h4 : 4 * ((1 - f.discrim) / 4) = 1 - f.discrim := by omega
    have h4'' : 4 * (r₀ * r₁) = 1 - f.b ^ 2 := by
      have hmul : (2 * r₀) * (2 * r₁) = (1 - f.b) * (1 + f.b) := by
        dsimp [r₀, r₁]
        rw [hsub, hadd]
      linarith
    have h4' : 4 * (r₀ * r₁ + f.a * f.c) = 1 - f.discrim := by
      rw [discrim_def, _root_.discrim]
      linarith
    omega
  rw [Matrix.det_fin_two, automorphMatrix_apply_zero_zero_of_emod_four_eq_one h1,
    automorphMatrix_apply_one_one_of_emod_four_eq_one h1, automorphMatrix_apply_zero_one,
    automorphMatrix_apply_one_zero, hq]
  change (u + r₀ * v) * (u + r₁ * v) - f.a * v * (-f.c * v) =
    u ^ 2 + u * v + (r₀ * r₁ + f.a * f.c) * v ^ 2
  linear_combination u * v * hsum

/-- When `f.discrim % 4 = 0`, the trace of `automorphMatrix f u v` is `2 * u`. -/
theorem trace_automorphMatrix_of_emod_four_eq_zero {f : BinaryQuadraticForm ℤ}
    (h0 : f.discrim % 4 = 0) (u v : ℤ) :
    (automorphMatrix f u v).trace = 2 * u := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    automorphMatrix_apply_zero_zero_of_emod_four_eq_zero h0,
    automorphMatrix_apply_one_one_of_emod_four_eq_zero h0]
  ring

/-- When `f.discrim % 4 = 1`, the trace of `automorphMatrix f u v` is `2 * u + v`. -/
theorem trace_automorphMatrix_of_emod_four_eq_one {f : BinaryQuadraticForm ℤ}
    (h1 : f.discrim % 4 = 1) (u v : ℤ) :
    (automorphMatrix f u v).trace = 2 * u + v := by
  have hsub := two_mul_one_sub_ediv_two_of_discrim_emod_four_eq_one h1
  have hadd := two_mul_one_add_ediv_two_of_discrim_emod_four_eq_one h1
  have hsum : (1 - f.b) / 2 + (1 + f.b) / 2 = 1 := by omega
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    automorphMatrix_apply_zero_zero_of_emod_four_eq_one h1,
    automorphMatrix_apply_one_one_of_emod_four_eq_one h1]
  linear_combination v * hsum

/-- One step of the right row-vector automorph action `[x, y] ↦ [x, y] * automorphMatrix f u v`. -/
def automorphStep (f : BinaryQuadraticForm ℤ) (u v : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  rowMulMat (automorphMatrix f u v) p

/-- Definitional formula for `automorphStep`. -/
theorem automorphStep_def (f : BinaryQuadraticForm ℤ) (u v : ℤ) (p : ℤ × ℤ) :
    automorphStep f u v p = rowMulMat (automorphMatrix f u v) p := by rfl

/-- First coordinate of `automorphStep f u v p`. -/
@[simp, grind =]
theorem automorphStep_fst (f : BinaryQuadraticForm ℤ) (u v : ℤ) (p : ℤ × ℤ) :
    (automorphStep f u v p).1 = p.1 * automorphMatrix f u v 0 0 + p.2 * (-f.c * v) := by
  simp [automorphStep_def, rowMulMat_def]

/-- Second coordinate of `automorphStep f u v p`. -/
@[simp, grind =]
theorem automorphStep_snd (f : BinaryQuadraticForm ℤ) (u v : ℤ) (p : ℤ × ℤ) :
    (automorphStep f u v p).2 = p.1 * (f.a * v) + p.2 * automorphMatrix f u v 1 1 := by
  simp [automorphStep_def, rowMulMat_def]

/-- Evaluating `f` after `automorphStep f u v` scales `f.eval p.1 p.2` by
`(automorphMatrix f u v).det`. -/
theorem eval_automorphStep (f : BinaryQuadraticForm ℤ) (u v : ℤ) (p : ℤ × ℤ) :
    f.eval (automorphStep f u v p).1 (automorphStep f u v p).2 =
      (automorphMatrix f u v).det * f.eval p.1 p.2 := by
  rcases f.discrim_emod_four_eq_zero_or_one with h0 | h1
  · have hb := two_mul_ediv_two_of_discrim_emod_four_eq_zero h0
    set r := f.b / 2
    have hb' : f.b = 2 * r := hb.symm
    simp only [eval_def, automorphStep_fst, automorphStep_snd, Matrix.det_fin_two,
      automorphMatrix_apply_zero_zero_of_emod_four_eq_zero h0,
      automorphMatrix_apply_one_one_of_emod_four_eq_zero h0,
      automorphMatrix_apply_zero_one, automorphMatrix_apply_one_zero]
    change f.a * (p.1 * (u - r * v) + p.2 * (-f.c * v)) ^ 2 +
        f.b * (p.1 * (u - r * v) + p.2 * (-f.c * v)) * (p.1 * (f.a * v) + p.2 * (u + r * v)) +
        f.c * (p.1 * (f.a * v) + p.2 * (u + r * v)) ^ 2 =
      ((u - r * v) * (u + r * v) - f.a * v * (-f.c * v)) *
        (f.a * p.1 ^ 2 + f.b * p.1 * p.2 + f.c * p.2 ^ 2)
    rw [hb']
    ring
  · have hsub := two_mul_one_sub_ediv_two_of_discrim_emod_four_eq_one h1
    have hadd := two_mul_one_add_ediv_two_of_discrim_emod_four_eq_one h1
    set r₀ := (1 - f.b) / 2
    set r₁ := (1 + f.b) / 2
    have hb : f.b = r₁ - r₀ := by omega
    simp only [eval_def, automorphStep_fst, automorphStep_snd, Matrix.det_fin_two,
      automorphMatrix_apply_zero_zero_of_emod_four_eq_one h1,
      automorphMatrix_apply_one_one_of_emod_four_eq_one h1,
      automorphMatrix_apply_zero_one, automorphMatrix_apply_one_zero]
    change f.a * (p.1 * (u + r₀ * v) + p.2 * (-f.c * v)) ^ 2 +
        f.b * (p.1 * (u + r₀ * v) + p.2 * (-f.c * v)) * (p.1 * (f.a * v) + p.2 * (u + r₁ * v)) +
        f.c * (p.1 * (f.a * v) + p.2 * (u + r₁ * v)) ^ 2 =
      ((u + r₀ * v) * (u + r₁ * v) - f.a * v * (-f.c * v)) *
        (f.a * p.1 ^ 2 + f.b * p.1 * p.2 + f.c * p.2 ^ 2)
    rw [hb]
    ring

/-- The element `u + v * ρ_Δ` expressed in the integral quadratic-order model
`QuadraticAlgebra ℤ ((Δ - Δ ^ 2) / 4) Δ` (with basis `1, (Δ + √Δ) / 2`) via the shift
`(u, v) ↦ ⟨u - Δ / 2 * v, v⟩`, where `Δ = f.discrim`. -/
def automorphOrderElem (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    QuadraticAlgebra ℤ ((f.discrim - f.discrim ^ 2) / 4) f.discrim :=
  ⟨u - f.discrim / 2 * v, v⟩

/-- Definitional formula for `automorphOrderElem`. -/
theorem automorphOrderElem_def (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    automorphOrderElem f u v = ⟨u - f.discrim / 2 * v, v⟩ := by rfl

/-- Real coordinate of `automorphOrderElem f u v`. -/
@[simp, grind =]
theorem automorphOrderElem_re (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    (automorphOrderElem f u v).re = u - f.discrim / 2 * v := by rfl

/-- Imaginary coordinate of `automorphOrderElem f u v`. -/
@[simp, grind =]
theorem automorphOrderElem_im (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    (automorphOrderElem f u v).im = v := by rfl

/-- The quadratic norm of `automorphOrderElem f u v` in `QuadraticAlgebra ℤ ((Δ - Δ ^ 2) / 4) Δ`
coincides with `(automorphMatrix f u v).det`. -/
theorem norm_automorphOrderElem (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    (automorphOrderElem f u v).norm = (automorphMatrix f u v).det := by
  have hp := QuadraticOrder.parameter_discr f.discrim f.discrim_emod_four_eq_zero_or_one
  rw [QuadraticAlgebra.discr_def] at hp
  have h4n : 4 * (automorphOrderElem f u v).norm =
      (2 * (u - f.discrim / 2 * v) + f.discrim * v) ^ 2 - f.discrim * v ^ 2 := by
    rw [QuadraticAlgebra.norm_def, automorphOrderElem_re, automorphOrderElem_im]
    linear_combination -v ^ 2 * hp
  rcases f.discrim_emod_four_eq_zero_or_one with h0 | h1
  · rw [det_automorphMatrix_of_emod_four_eq_zero h0]
    have h2 : 2 * (f.discrim / 2) = f.discrim := by omega
    have h4 : 4 * (f.discrim / 4) = f.discrim := by omega
    have h4d : 4 * (u ^ 2 - f.discrim / 4 * v ^ 2) =
        (2 * (u - f.discrim / 2 * v) + f.discrim * v) ^ 2 - f.discrim * v ^ 2 := by
      have hmid : 2 * (u - f.discrim / 2 * v) + f.discrim * v = 2 * u := by
        linear_combination -v * h2
      rw [hmid]
      linear_combination -v ^ 2 * h4
    omega
  · rw [det_automorphMatrix_of_emod_four_eq_one h1]
    have h2 : 2 * (f.discrim / 2) = f.discrim - 1 := by omega
    have h4 : 4 * ((1 - f.discrim) / 4) = 1 - f.discrim := by omega
    have h4d : 4 * (u ^ 2 + u * v + (1 - f.discrim) / 4 * v ^ 2) =
        (2 * (u - f.discrim / 2 * v) + f.discrim * v) ^ 2 - f.discrim * v ^ 2 := by
      have hmid : 2 * (u - f.discrim / 2 * v) + f.discrim * v = 2 * u + v := by
        linear_combination -v * h2
      rw [hmid]
      linear_combination v ^ 2 * h4
    omega

/-- The algebra norm of the image of `automorphOrderElem f u v` in the embedded quadratic order
`TauCeti.QuadraticOrder.toSubalgebra f.discrim _` equals `(automorphMatrix f u v).det`. -/
theorem algebraNorm_equivToSubalgebra_automorphOrderElem (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    Algebra.norm ℤ
        (QuadraticOrder.equivToSubalgebra f.discrim f.discrim_emod_four_eq_zero_or_one
          (automorphOrderElem f u v)) =
      (automorphMatrix f u v).det := by
  rw [QuadraticOrder.norm_equivToSubalgebra, norm_automorphOrderElem]

/-- `automorphOrderElem f u v` is a unitary (norm-one) element of the integral quadratic-order
model if and only if `(automorphMatrix f u v).det = 1`. -/
theorem automorphOrderElem_mem_unitary_iff (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    automorphOrderElem f u v ∈
        unitary (QuadraticAlgebra ℤ ((f.discrim - f.discrim ^ 2) / 4) f.discrim) ↔
      (automorphMatrix f u v).det = 1 := by
  rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, norm_automorphOrderElem]

end AutomorphMatrix

/-! ### Real module and order embeddings -/

section RealEmbeddings

/-- Real embedding `x * a + y * (b + √Δ) / 2` of a coordinate pair `(x, y)` into the real form
module of `f`. -/
noncomputable def formEmbed (f : BinaryQuadraticForm ℤ) (x y : ℤ) : ℝ :=
  (x : ℝ) * (f.a : ℝ) + (y : ℝ) * (((f.b : ℝ) + Real.sqrt (f.discrim : ℝ)) / 2)

/-- Definitional formula for `formEmbed`. -/
theorem formEmbed_def (f : BinaryQuadraticForm ℤ) (x y : ℤ) :
    formEmbed f x y =
      (x : ℝ) * (f.a : ℝ) + (y : ℝ) * (((f.b : ℝ) + Real.sqrt (f.discrim : ℝ)) / 2) := by rfl

/-- Conjugate real embedding `x * a + y * (b - √Δ) / 2` of a coordinate pair `(x, y)` into the
real form module of `f`. -/
noncomputable def formEmbedConj (f : BinaryQuadraticForm ℤ) (x y : ℤ) : ℝ :=
  (x : ℝ) * (f.a : ℝ) + (y : ℝ) * (((f.b : ℝ) - Real.sqrt (f.discrim : ℝ)) / 2)

/-- Definitional formula for `formEmbedConj`. -/
theorem formEmbedConj_def (f : BinaryQuadraticForm ℤ) (x y : ℤ) :
    formEmbedConj f x y =
      (x : ℝ) * (f.a : ℝ) + (y : ℝ) * (((f.b : ℝ) - Real.sqrt (f.discrim : ℝ)) / 2) := by rfl

/-- Real embedding `u + v * ρ_Δ` of a quadratic-order coordinate pair `(u, v)` at discriminant `Δ`,
where `ρ_Δ = √Δ / 2` if `Δ % 4 = 0` and `ρ_Δ = (1 + √Δ) / 2` otherwise. -/
noncomputable def orderEmbed (Δ u v : ℤ) : ℝ :=
  if Δ % 4 = 0 then (u : ℝ) + (v : ℝ) * (Real.sqrt (Δ : ℝ) / 2)
  else (u : ℝ) + (v : ℝ) * ((1 + Real.sqrt (Δ : ℝ)) / 2)

/-- Definitional formula for `orderEmbed`. -/
theorem orderEmbed_def (Δ u v : ℤ) :
    orderEmbed Δ u v =
      if Δ % 4 = 0 then (u : ℝ) + (v : ℝ) * (Real.sqrt (Δ : ℝ) / 2)
      else (u : ℝ) + (v : ℝ) * ((1 + Real.sqrt (Δ : ℝ)) / 2) := by rfl

/-- Evaluation of `orderEmbed` when `Δ % 4 = 0`. -/
@[simp]
theorem orderEmbed_of_emod_four_eq_zero {Δ : ℤ} (h0 : Δ % 4 = 0) (u v : ℤ) :
    orderEmbed Δ u v = (u : ℝ) + (v : ℝ) * (Real.sqrt (Δ : ℝ) / 2) := by
  rw [orderEmbed_def, ite_eq_left h0]

/-- Evaluation of `orderEmbed` when `Δ % 4 = 1`. -/
@[simp]
theorem orderEmbed_of_emod_four_eq_one {Δ : ℤ} (h1 : Δ % 4 = 1) (u v : ℤ) :
    orderEmbed Δ u v = (u : ℝ) + (v : ℝ) * ((1 + Real.sqrt (Δ : ℝ)) / 2) := by
  have hne : Δ % 4 ≠ 0 := by omega
  rw [orderEmbed_def, ite_eq_right hne]

/-- Conjugate real embedding `u + v * ρ_Δ'` of a quadratic-order coordinate pair `(u, v)` at
discriminant `Δ`, where `ρ_Δ' = -√Δ / 2` if `Δ % 4 = 0` and `ρ_Δ' = (1 - √Δ) / 2` otherwise. -/
noncomputable def orderEmbedConj (Δ u v : ℤ) : ℝ :=
  if Δ % 4 = 0 then (u : ℝ) - (v : ℝ) * (Real.sqrt (Δ : ℝ) / 2)
  else (u : ℝ) + (v : ℝ) * ((1 - Real.sqrt (Δ : ℝ)) / 2)

/-- Definitional formula for `orderEmbedConj`. -/
theorem orderEmbedConj_def (Δ u v : ℤ) :
    orderEmbedConj Δ u v =
      if Δ % 4 = 0 then (u : ℝ) - (v : ℝ) * (Real.sqrt (Δ : ℝ) / 2)
      else (u : ℝ) + (v : ℝ) * ((1 - Real.sqrt (Δ : ℝ)) / 2) := by rfl

/-- Evaluation of `orderEmbedConj` when `Δ % 4 = 0`. -/
@[simp]
theorem orderEmbedConj_of_emod_four_eq_zero {Δ : ℤ} (h0 : Δ % 4 = 0) (u v : ℤ) :
    orderEmbedConj Δ u v = (u : ℝ) - (v : ℝ) * (Real.sqrt (Δ : ℝ) / 2) := by
  rw [orderEmbedConj_def, ite_eq_left h0]

/-- Evaluation of `orderEmbedConj` when `Δ % 4 = 1`. -/
@[simp]
theorem orderEmbedConj_of_emod_four_eq_one {Δ : ℤ} (h1 : Δ % 4 = 1) (u v : ℤ) :
    orderEmbedConj Δ u v = (u : ℝ) + (v : ℝ) * ((1 - Real.sqrt (Δ : ℝ)) / 2) := by
  have hne : Δ % 4 ≠ 0 := by omega
  rw [orderEmbedConj_def, ite_eq_right hne]

/-- Scaling the input coordinates `(x, y)` by `s : ℤ` scales `formEmbed f` by `(s : ℝ)`. -/
theorem formEmbed_mul_pair (f : BinaryQuadraticForm ℤ) (s x y : ℤ) :
    formEmbed f (s * x) (s * y) = (s : ℝ) * formEmbed f x y := by
  simp only [formEmbed_def, Int.cast_mul]
  ring

/-- Scaling the input coordinates `(x, y)` by `s : ℤ` scales `formEmbedConj f` by `(s : ℝ)`. -/
theorem formEmbedConj_mul_pair (f : BinaryQuadraticForm ℤ) (s x y : ℤ) :
    formEmbedConj f (s * x) (s * y) = (s : ℝ) * formEmbedConj f x y := by
  simp only [formEmbedConj_def, Int.cast_mul]
  ring

/-- When `0 ≤ f.discrim`, the product `formEmbed f x y * formEmbedConj f x y` equals
`(f.a : ℝ) * (f.eval x y : ℝ)`. -/
theorem formEmbed_mul_formEmbedConj {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim) (x y : ℤ) :
    formEmbed f x y * formEmbedConj f x y = (f.a : ℝ) * (f.eval x y : ℝ) := by
  have hsq : Real.sqrt (f.discrim : ℝ) ^ 2 = (f.discrim : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast hΔ)
  have hdisc : (f.discrim : ℝ) = (f.b : ℝ) ^ 2 - 4 * (f.a : ℝ) * (f.c : ℝ) := by
    rw [discrim_def, _root_.discrim]
    push_cast
    ring
  simp only [formEmbed_def, formEmbedConj_def, eval_def, Int.cast_add, Int.cast_mul, Int.cast_pow]
  linear_combination -((y : ℝ) ^ 2 / 4) * (hsq.trans hdisc)

/-- The difference `formEmbed f x y - formEmbedConj f x y` equals
`(y : ℝ) * Real.sqrt (f.discrim : ℝ)`. -/
theorem formEmbed_sub_formEmbedConj (f : BinaryQuadraticForm ℤ) (x y : ℤ) :
    formEmbed f x y - formEmbedConj f x y = (y : ℝ) * Real.sqrt (f.discrim : ℝ) := by
  simp only [formEmbed_def, formEmbedConj_def]
  ring

/-- When `0 ≤ f.discrim`, `automorphStep f u v` acts on `formEmbed f` by multiplication by
`orderEmbed f.discrim u v`. -/
theorem formEmbed_automorphStep {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim) (u v : ℤ)
    (p : ℤ × ℤ) :
    formEmbed f (automorphStep f u v p).1 (automorphStep f u v p).2 =
      orderEmbed f.discrim u v * formEmbed f p.1 p.2 := by
  have hsq : Real.sqrt (f.discrim : ℝ) ^ 2 = (f.b : ℝ) ^ 2 - 4 * (f.a : ℝ) * (f.c : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast hΔ), discrim_def, _root_.discrim]
    push_cast
    ring
  rcases f.discrim_emod_four_eq_zero_or_one with h0 | h1
  · have hb : (2 : ℝ) * ((f.b / 2 : ℤ) : ℝ) = (f.b : ℝ) := by
      exact_mod_cast two_mul_ediv_two_of_discrim_emod_four_eq_zero h0
    simp only [formEmbed_def, automorphStep_fst, automorphStep_snd,
      automorphMatrix_apply_zero_zero_of_emod_four_eq_zero h0,
      automorphMatrix_apply_one_one_of_emod_four_eq_zero h0,
      orderEmbed_of_emod_four_eq_zero h0, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg]
    linear_combination
      (-(p.1 : ℝ) * (f.a : ℝ) * (v : ℝ) / 2 +
        (p.2 : ℝ) * (v : ℝ) * ((f.b : ℝ) + Real.sqrt (f.discrim : ℝ)) / 4) * hb -
      ((p.2 : ℝ) * (v : ℝ) / 4) * hsq
  · have hsub : (2 : ℝ) * (((1 - f.b) / 2 : ℤ) : ℝ) = 1 - (f.b : ℝ) := by
      exact_mod_cast two_mul_one_sub_ediv_two_of_discrim_emod_four_eq_one h1
    have hadd : (2 : ℝ) * (((1 + f.b) / 2 : ℤ) : ℝ) = 1 + (f.b : ℝ) := by
      exact_mod_cast two_mul_one_add_ediv_two_of_discrim_emod_four_eq_one h1
    simp only [formEmbed_def, automorphStep_fst, automorphStep_snd,
      automorphMatrix_apply_zero_zero_of_emod_four_eq_one h1,
      automorphMatrix_apply_one_one_of_emod_four_eq_one h1,
      orderEmbed_of_emod_four_eq_one h1, Int.cast_add, Int.cast_mul, Int.cast_neg]
    linear_combination
      ((p.1 : ℝ) * (f.a : ℝ) * (v : ℝ) / 2) * hsub +
      ((p.2 : ℝ) * (v : ℝ) * ((f.b : ℝ) + Real.sqrt (f.discrim : ℝ)) / 4) * hadd -
      ((p.2 : ℝ) * (v : ℝ) / 4) * hsq

/-- When `0 ≤ f.discrim`, `automorphStep f u v` acts on `formEmbedConj f` by multiplication by
`orderEmbedConj f.discrim u v`. -/
theorem formEmbedConj_automorphStep {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim) (u v : ℤ)
    (p : ℤ × ℤ) :
    formEmbedConj f (automorphStep f u v p).1 (automorphStep f u v p).2 =
      orderEmbedConj f.discrim u v * formEmbedConj f p.1 p.2 := by
  have hsq : Real.sqrt (f.discrim : ℝ) ^ 2 = (f.b : ℝ) ^ 2 - 4 * (f.a : ℝ) * (f.c : ℝ) := by
    rw [Real.sq_sqrt (by exact_mod_cast hΔ), discrim_def, _root_.discrim]
    push_cast
    ring
  rcases f.discrim_emod_four_eq_zero_or_one with h0 | h1
  · have hb : (2 : ℝ) * ((f.b / 2 : ℤ) : ℝ) = (f.b : ℝ) := by
      exact_mod_cast two_mul_ediv_two_of_discrim_emod_four_eq_zero h0
    simp only [formEmbedConj_def, automorphStep_fst, automorphStep_snd,
      automorphMatrix_apply_zero_zero_of_emod_four_eq_zero h0,
      automorphMatrix_apply_one_one_of_emod_four_eq_zero h0,
      orderEmbedConj_of_emod_four_eq_zero h0, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_neg]
    linear_combination
      (-(p.1 : ℝ) * (f.a : ℝ) * (v : ℝ) / 2 +
        (p.2 : ℝ) * (v : ℝ) * ((f.b : ℝ) - Real.sqrt (f.discrim : ℝ)) / 4) * hb -
      ((p.2 : ℝ) * (v : ℝ) / 4) * hsq
  · have hsub : (2 : ℝ) * (((1 - f.b) / 2 : ℤ) : ℝ) = 1 - (f.b : ℝ) := by
      exact_mod_cast two_mul_one_sub_ediv_two_of_discrim_emod_four_eq_one h1
    have hadd : (2 : ℝ) * (((1 + f.b) / 2 : ℤ) : ℝ) = 1 + (f.b : ℝ) := by
      exact_mod_cast two_mul_one_add_ediv_two_of_discrim_emod_four_eq_one h1
    simp only [formEmbedConj_def, automorphStep_fst, automorphStep_snd,
      automorphMatrix_apply_zero_zero_of_emod_four_eq_one h1,
      automorphMatrix_apply_one_one_of_emod_four_eq_one h1,
      orderEmbedConj_of_emod_four_eq_one h1, Int.cast_add, Int.cast_mul, Int.cast_neg]
    linear_combination
      ((p.1 : ℝ) * (f.a : ℝ) * (v : ℝ) / 2) * hsub +
      ((p.2 : ℝ) * (v : ℝ) * ((f.b : ℝ) - Real.sqrt (f.discrim : ℝ)) / 4) * hadd -
      ((p.2 : ℝ) * (v : ℝ) / 4) * hsq

/-- When `0 ≤ f.discrim`, `orderEmbed f.discrim u v * orderEmbedConj f.discrim u v` equals
`((automorphMatrix f u v).det : ℝ)`. -/
theorem orderEmbed_mul_orderEmbedConj {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim) (u v : ℤ) :
    orderEmbed f.discrim u v * orderEmbedConj f.discrim u v =
      ((automorphMatrix f u v).det : ℝ) := by
  have hsq : Real.sqrt (f.discrim : ℝ) ^ 2 = (f.discrim : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast hΔ)
  rcases f.discrim_emod_four_eq_zero_or_one with h0 | h1
  · rw [orderEmbed_of_emod_four_eq_zero h0, orderEmbedConj_of_emod_four_eq_zero h0,
      det_automorphMatrix_of_emod_four_eq_zero h0]
    have h4 : (4 : ℝ) * ((f.discrim / 4 : ℤ) : ℝ) = (f.discrim : ℝ) := by
      exact_mod_cast (show 4 * (f.discrim / 4) = f.discrim by omega)
    push_cast
    linear_combination -((v : ℝ) ^ 2 / 4) * hsq + ((v : ℝ) ^ 2 / 4) * h4
  · rw [orderEmbed_of_emod_four_eq_one h1, orderEmbedConj_of_emod_four_eq_one h1,
      det_automorphMatrix_of_emod_four_eq_one h1]
    have h4 : (4 : ℝ) * (((1 - f.discrim) / 4 : ℤ) : ℝ) = 1 - (f.discrim : ℝ) := by
      exact_mod_cast (show 4 * ((1 - f.discrim) / 4) = 1 - f.discrim by omega)
    push_cast
    linear_combination -((v : ℝ) ^ 2 / 4) * hsq - ((v : ℝ) ^ 2 / 4) * h4

/-- The sum `orderEmbed f.discrim u v + orderEmbedConj f.discrim u v` equals
`((automorphMatrix f u v).trace : ℝ)`. -/
theorem orderEmbed_add_orderEmbedConj (f : BinaryQuadraticForm ℤ) (u v : ℤ) :
    orderEmbed f.discrim u v + orderEmbedConj f.discrim u v =
      ((automorphMatrix f u v).trace : ℝ) := by
  rcases f.discrim_emod_four_eq_zero_or_one with h0 | h1
  · rw [orderEmbed_of_emod_four_eq_zero h0, orderEmbedConj_of_emod_four_eq_zero h0,
      trace_automorphMatrix_of_emod_four_eq_zero h0]
    push_cast
    ring
  · rw [orderEmbed_of_emod_four_eq_one h1, orderEmbedConj_of_emod_four_eq_one h1,
      trace_automorphMatrix_of_emod_four_eq_one h1]
    push_cast
    ring

end RealEmbeddings

/-! ### Integer-power norm-one automorph orbit action -/

section AutomorphZPow

/-- The norm-one automorph matrix `automorphMatrix f u v` bundled as an element of `SL(2, ℤ)` when
its determinant equals `1`. -/
def automorphSL (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) : SL(2, ℤ) :=
  ⟨automorphMatrix f u v, hdet⟩

/-- Definitional formula for `automorphSL`. -/
theorem automorphSL_def (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) :
    automorphSL f u v hdet = ⟨automorphMatrix f u v, hdet⟩ := by rfl

/-- Coercion of `automorphSL f u v hdet` to `Matrix (Fin 2) (Fin 2) ℤ` equals
`automorphMatrix f u v`. -/
@[simp, grind =]
theorem coe_automorphSL (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) :
    ((automorphSL f u v hdet : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      automorphMatrix f u v := by rfl

/-- Integer-indexed right orbit action of the norm-one automorph `automorphSL f u v hdet` on
`ℤ × ℤ`, sending `p` to `rowMulMat ((automorphSL f u v hdet ^ k : SL(2, ℤ)) : Matrix _ _ ℤ) p`. -/
def automorphZPow (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  rowMulMat ((automorphSL f u v hdet ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) p

/-- Definitional formula for `automorphZPow`. -/
theorem automorphZPow_def (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k : ℤ) (p : ℤ × ℤ) :
    automorphZPow f u v hdet k p =
      rowMulMat ((automorphSL f u v hdet ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) p := by rfl

/-- The zeroth power of `automorphZPow` is the identity on `ℤ × ℤ`. -/
@[simp, grind =]
theorem automorphZPow_zero (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (p : ℤ × ℤ) :
    automorphZPow f u v hdet 0 p = p := by
  simp [automorphZPow_def]

/-- The first power of `automorphZPow` coincides with `automorphStep f u v`. -/
@[simp, grind =]
theorem automorphZPow_one (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (p : ℤ × ℤ) :
    automorphZPow f u v hdet 1 p = automorphStep f u v p := by
  simp [automorphZPow_def, automorphStep_def]

/-- Additive exponent law for `automorphZPow`: exponent `k₁ + k₂` applies `k₁` followed by `k₂`. -/
theorem automorphZPow_add (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k₁ k₂ : ℤ) (p : ℤ × ℤ) :
    automorphZPow f u v hdet (k₁ + k₂) p =
      automorphZPow f u v hdet k₂ (automorphZPow f u v hdet k₁ p) := by
  rw [automorphZPow_def, zpow_add, SpecialLinearGroup.coe_mul, rowMulMat_mul, ← automorphZPow_def,
    ← automorphZPow_def]

/-- Inverse law: applying exponent `-k` after exponent `k` recovers `p`. -/
@[simp, grind =]
theorem automorphZPow_neg_apply (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k : ℤ) (p : ℤ × ℤ) :
    automorphZPow f u v hdet (-k) (automorphZPow f u v hdet k p) = p := by
  rw [← automorphZPow_add, add_neg_cancel, automorphZPow_zero]

/-- Inverse law: applying exponent `k` after exponent `-k` recovers `p`. -/
@[simp, grind =]
theorem automorphZPow_apply_neg (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k : ℤ) (p : ℤ × ℤ) :
    automorphZPow f u v hdet k (automorphZPow f u v hdet (-k) p) = p := by
  rw [← automorphZPow_add, neg_add_cancel, automorphZPow_zero]

/-- Coordinatewise scaling `(s * x, s * y)` commutes with `automorphZPow`. -/
theorem automorphZPow_pair_mul (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k s x y : ℤ) :
    automorphZPow f u v hdet k (s * x, s * y) =
      (s * (automorphZPow f u v hdet k (x, y)).1,
        s * (automorphZPow f u v hdet k (x, y)).2) :=
  rowMulMat_pair_mul _ s x y

private theorem eval_automorphZPow_nat (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (n : ℕ) (p : ℤ × ℤ) :
    f.eval (automorphZPow f u v hdet (n : ℤ) p).1 (automorphZPow f u v hdet (n : ℤ) p).2 =
      f.eval p.1 p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, automorphZPow_add, automorphZPow_one, eval_automorphStep, hdet, one_mul, ih]

/-- Every integer power of a norm-one automorph preserves `f.eval`. -/
theorem eval_automorphZPow (f : BinaryQuadraticForm ℤ) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k : ℤ) (p : ℤ × ℤ) :
    f.eval (automorphZPow f u v hdet k p).1 (automorphZPow f u v hdet k p).2 =
      f.eval p.1 p.2 := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    exact eval_automorphZPow_nat f u v hdet n p
  | negSucc n =>
    set q := automorphZPow f u v hdet (Int.negSucc n) p
    have hp : p = automorphZPow f u v hdet ((n + 1 : ℕ) : ℤ) q := by
      have h := (automorphZPow_apply_neg f u v hdet ((n + 1 : ℕ) : ℤ) p).symm
      rwa [Nat.cast_succ, ← Int.negSucc_eq] at h
    conv_rhs => rw [hp]
    exact (eval_automorphZPow_nat f u v hdet (n + 1) q).symm

private theorem formEmbed_automorphZPow_nat {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim)
    (u v : ℤ) (hdet : (automorphMatrix f u v).det = 1) (n : ℕ) (p : ℤ × ℤ) :
    formEmbed f (automorphZPow f u v hdet (n : ℤ) p).1 (automorphZPow f u v hdet (n : ℤ) p).2 =
      orderEmbed f.discrim u v ^ n * formEmbed f p.1 p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, automorphZPow_add, automorphZPow_one, formEmbed_automorphStep hΔ, ih,
      pow_succ', mul_assoc]

/-- When `0 ≤ f.discrim` and `(automorphMatrix f u v).det = 1`, `automorphZPow f u v hdet k`
scales `formEmbed f` by `orderEmbed f.discrim u v ^ k`. -/
theorem formEmbed_automorphZPow {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k : ℤ) (p : ℤ × ℤ) :
    formEmbed f (automorphZPow f u v hdet k p).1 (automorphZPow f u v hdet k p).2 =
      orderEmbed f.discrim u v ^ k * formEmbed f p.1 p.2 := by
  have hprod : orderEmbed f.discrim u v * orderEmbedConj f.discrim u v = 1 := by
    rw [orderEmbed_mul_orderEmbedConj hΔ, hdet, Int.cast_one]
  have hτ0 : orderEmbed f.discrim u v ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact formEmbed_automorphZPow_nat hΔ u v hdet n p
  | negSucc n =>
    set q := automorphZPow f u v hdet (Int.negSucc n) p
    have hp : p = automorphZPow f u v hdet ((n + 1 : ℕ) : ℤ) q := by
      have h := (automorphZPow_apply_neg f u v hdet ((n + 1 : ℕ) : ℤ) p).symm
      rwa [Nat.cast_succ, ← Int.negSucc_eq] at h
    have hstep := formEmbed_automorphZPow_nat hΔ u v hdet (n + 1) q
    rw [← hp] at hstep
    have hexp : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, Nat.cast_succ]
    rw [hexp, zpow_neg, zpow_natCast, hstep, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero (n + 1) hτ0), one_mul]

private theorem formEmbedConj_automorphZPow_nat {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim)
    (u v : ℤ) (hdet : (automorphMatrix f u v).det = 1) (n : ℕ) (p : ℤ × ℤ) :
    formEmbedConj f (automorphZPow f u v hdet (n : ℤ) p).1
        (automorphZPow f u v hdet (n : ℤ) p).2 =
      orderEmbedConj f.discrim u v ^ n * formEmbedConj f p.1 p.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, automorphZPow_add, automorphZPow_one, formEmbedConj_automorphStep hΔ, ih,
      pow_succ', mul_assoc]

/-- When `0 ≤ f.discrim` and `(automorphMatrix f u v).det = 1`, `automorphZPow f u v hdet k`
scales `formEmbedConj f` by `orderEmbed f.discrim u v ^ (-k)`. -/
theorem formEmbedConj_automorphZPow {f : BinaryQuadraticForm ℤ} (hΔ : 0 ≤ f.discrim) (u v : ℤ)
    (hdet : (automorphMatrix f u v).det = 1) (k : ℤ) (p : ℤ × ℤ) :
    formEmbedConj f (automorphZPow f u v hdet k p).1
        (automorphZPow f u v hdet k p).2 =
      orderEmbed f.discrim u v ^ (-k) * formEmbedConj f p.1 p.2 := by
  have hprod : orderEmbed f.discrim u v * orderEmbedConj f.discrim u v = 1 := by
    rw [orderEmbed_mul_orderEmbedConj hΔ, hdet, Int.cast_one]
  have hτ0 : orderEmbed f.discrim u v ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hconj : orderEmbedConj f.discrim u v = (orderEmbed f.discrim u v)⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, formEmbedConj_automorphZPow_nat hΔ u v hdet n p, hconj, zpow_neg,
      zpow_natCast, inv_pow]
  | negSucc n =>
    set q := automorphZPow f u v hdet (Int.negSucc n) p
    have hp : p = automorphZPow f u v hdet ((n + 1 : ℕ) : ℤ) q := by
      have h := (automorphZPow_apply_neg f u v hdet ((n + 1 : ℕ) : ℤ) p).symm
      rwa [Nat.cast_succ, ← Int.negSucc_eq] at h
    have hstep := formEmbedConj_automorphZPow_nat hΔ u v hdet (n + 1) q
    rw [← hp, hconj, inv_pow] at hstep
    have hexp : -(Int.negSucc n : ℤ) = ((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, neg_neg, Nat.cast_succ]
    rw [hexp, zpow_natCast, hstep, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero (n + 1) hτ0), one_mul]

end AutomorphZPow

/-! ### Fundamental-domain orbit-representative bounds and square completion -/

section OrbitBounds

private theorem exists_zpow_mem_Icc {r τ : ℝ} (hr : 0 < r) (hτ : 1 < τ) :
    ∃ n : ℤ, 1 / τ ≤ r * τ ^ n ∧ r * τ ^ n ≤ 1 := by
  have hτpos : 0 < τ := by linarith
  obtain ⟨m, hlo, hhi⟩ := exists_mem_Ioc_zpow hr hτ
  refine ⟨-(m + 1), ?_, ?_⟩
  · have hpos : 0 < τ ^ (m + 1) := zpow_pos hτpos (m + 1)
    rw [zpow_neg, div_le_iff₀ hτpos]
    have hmul : 1 * τ ^ (m + 1) ≤ r * τ := by
      have h1 : τ ^ m * τ ≤ r * τ := mul_le_mul_of_nonneg_right hlo.le hτpos.le
      rw [← zpow_add_one₀ hτpos.ne'] at h1
      linarith
    have hdiv : 1 ≤ r * τ / τ ^ (m + 1) := (le_div_iff₀ hpos).mpr hmul
    linarith [show r * τ / τ ^ (m + 1) = r * (τ ^ (m + 1))⁻¹ * τ by ring]
  · have hpos : 0 < τ ^ (m + 1) := zpow_pos hτpos (m + 1)
    rw [zpow_neg]
    have hdiv : r / τ ^ (m + 1) ≤ 1 := (div_le_one hpos).mpr hhi
    linarith [show r / τ ^ (m + 1) = r * (τ ^ (m + 1))⁻¹ by ring]

private theorem sub_le_of_prod_pos {g₀ g₀' A τ : ℝ} (hA : 0 < A) (hτ : 0 < τ)
    (hlo : A / Real.sqrt τ ≤ |g₀|) (hhi : |g₀| ≤ A * Real.sqrt τ)
    (hprod : g₀ * g₀' = A ^ 2) :
    g₀ - g₀' ≤ A * Real.sqrt τ * (1 - 1 / τ) := by
  have hsqrtτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsqrtτ_sq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hdiff : A * Real.sqrt τ - A / Real.sqrt τ = A * Real.sqrt τ * (1 - 1 / τ) := by
    field_simp [hτ.ne', hsqrtτ.ne']
    nlinarith [hsqrtτ_sq]
  rw [← hdiff]
  have hA_mul : (A / Real.sqrt τ) * (A * Real.sqrt τ) = A ^ 2 := by
    field_simp [hsqrtτ.ne']
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    nlinarith [hA]
  rcases lt_or_gt_of_ne hg₀_ne with hneg | hpos
  · rw [abs_of_neg hneg] at hlo hhi
    have hmul : (-g₀) * (-g₀') = A ^ 2 := by linarith [hprod]
    have hpos' : 0 ≤ -g₀' := by nlinarith [hmul, hA]
    have hle := mul_le_mul_of_nonneg_right hlo hpos'
    have h2 : -g₀' ≤ A * Real.sqrt τ := by nlinarith [hle, hmul, hA_mul, hlo]
    linarith
  · rw [abs_of_pos hpos] at hlo hhi
    have hpos' : 0 ≤ g₀' := by nlinarith [hprod, hA]
    have hle := mul_le_mul_of_nonneg_right hhi hpos'
    have h2 : A / Real.sqrt τ ≤ g₀' := by nlinarith [hle, hprod, hA_mul, hhi]
    linarith

private theorem sub_le_of_prod_neg {g₀ g₀' A τ : ℝ} (hA : 0 < A) (hτ : 0 < τ)
    (hlo : A / Real.sqrt τ ≤ |g₀|) (hhi : |g₀| ≤ A * Real.sqrt τ)
    (hle : g₀' ≤ g₀) (hprod : g₀ * g₀' = -A ^ 2) :
    g₀ - g₀' ≤ A * Real.sqrt τ * (1 + 1 / τ) := by
  have hsqrtτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsqrtτ_sq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hdiff : A * Real.sqrt τ + A / Real.sqrt τ = A * Real.sqrt τ * (1 + 1 / τ) := by
    field_simp [hτ.ne', hsqrtτ.ne']
    nlinarith [hsqrtτ_sq]
  rw [← hdiff]
  have hg₀_pos : 0 < g₀ := by
    by_contra hnp
    push Not at hnp
    have hg₀'_le : g₀' ≤ 0 := by linarith
    have : 0 ≤ g₀ * g₀' := mul_nonneg_of_nonpos_of_nonpos hnp hg₀'_le
    nlinarith [hA]
  rw [abs_of_pos hg₀_pos] at hlo hhi
  have hquad : 0 ≤ (g₀ - A / Real.sqrt τ) * (A * Real.sqrt τ - g₀) :=
    mul_nonneg (by linarith) (by linarith)
  have hA_mul : (A / Real.sqrt τ) * (A * Real.sqrt τ) = A ^ 2 := by
    field_simp [hsqrtτ.ne']
  have hmul_le : g₀ * (g₀ - g₀') ≤ g₀ * (A * Real.sqrt τ + A / Real.sqrt τ) := by
    nlinarith [hquad, hA_mul, hprod]
  exact le_of_mul_le_mul_left hmul_le hg₀_pos

/-- Fundamental-domain orbit-representative bound for indefinite integral binary quadratic forms:
if `f.a ≠ 0`, `0 < f.discrim`, `(automorphMatrix f u v).det = 1`, `1 < orderEmbed f.discrim u v`,
and `f.eval x y = m` with `m ≠ 0`, then `(x, y)` lies in the signed `automorphZPow`-orbit of a
solution `(x₀, y₀)` with `0 ≤ y₀` and
`(y₀ : ℝ) ≤ √(|f.a * m| * τ / f.discrim) * (1 ∓ 1 / τ)` according to the sign of `f.a * m`. -/
theorem exists_orbit_rep_of_eval_eq (f : BinaryQuadraticForm ℤ) (ha : f.a ≠ 0)
    (hΔ : 0 < f.discrim) {u v : ℤ} (hdet : (automorphMatrix f u v).det = 1)
    (hτ : 1 < orderEmbed f.discrim u v) {m : ℤ} (hm : m ≠ 0) {x y : ℤ} (hxy : f.eval x y = m) :
    ∃ s k x₀ y₀ : ℤ,
      (s = 1 ∨ s = -1) ∧
      (x, y) = (s * (automorphZPow f u v hdet k (x₀, y₀)).1,
        s * (automorphZPow f u v hdet k (x₀, y₀)).2) ∧
      f.eval x₀ y₀ = m ∧
      0 ≤ y₀ ∧
      (0 < f.a * m →
        (y₀ : ℝ) ≤
          Real.sqrt (|(f.a * m : ℝ)| * orderEmbed f.discrim u v / (f.discrim : ℝ)) *
            (1 - 1 / orderEmbed f.discrim u v)) ∧
      (f.a * m < 0 →
        (y₀ : ℝ) ≤
          Real.sqrt (|(f.a * m : ℝ)| * orderEmbed f.discrim u v / (f.discrim : ℝ)) *
            (1 + 1 / orderEmbed f.discrim u v)) := by
  let τ := orderEmbed f.discrim u v
  have hΔle : 0 ≤ f.discrim := hΔ.le
  have hΔpos : (0 : ℝ) < (f.discrim : ℝ) := by exact_mod_cast hΔ
  have hsqrtΔ : 0 < Real.sqrt (f.discrim : ℝ) := Real.sqrt_pos.mpr hΔpos
  have hτpos : 0 < τ := lt_trans zero_lt_one hτ
  have hsqrtτ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτpos
  have hsqrtτ_sq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτpos.le
  let g := formEmbed f x y
  let g' := formEmbedConj f x y
  have hgg' : g * g' = (f.a : ℝ) * (m : ℝ) := by
    have h := formEmbed_mul_formEmbedConj hΔle x y
    rw [hxy] at h
    exact h
  have ham_ne : (f.a : ℝ) * (m : ℝ) ≠ 0 := by
    have haR : (f.a : ℝ) ≠ 0 := by exact_mod_cast ha
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    exact mul_ne_zero haR hmR
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_mul] at hgg'
    exact ham_ne hgg'.symm
  have habs_am : 0 < |(f.a * m : ℝ)| := abs_pos.mpr ham_ne
  let A := Real.sqrt |(f.a * m : ℝ)|
  have hApos : 0 < A := Real.sqrt_pos.mpr habs_am
  have hAsq : A ^ 2 = |(f.a * m : ℝ)| := Real.sq_sqrt habs_am.le
  have hAτ_pos : 0 < A * Real.sqrt τ := mul_pos hApos hsqrtτ
  have hrpos : 0 < |g| / (A * Real.sqrt τ) := div_pos (abs_pos.mpr hg_ne) hAτ_pos
  obtain ⟨n, hn_lo, hn_hi⟩ := exists_zpow_mem_Icc hrpos hτ
  have hr_eq : |g| / (A * Real.sqrt τ) * τ ^ n * (A * Real.sqrt τ) = |g| * τ ^ n := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hAτ_pos.ne']
  have hband_hi : |g| * τ ^ n ≤ A * Real.sqrt τ := by
    have hmul := mul_le_mul_of_nonneg_right hn_hi hAτ_pos.le
    rwa [hr_eq, one_mul] at hmul
  have hband_lo : A / Real.sqrt τ ≤ |g| * τ ^ n := by
    have hmul := mul_le_mul_of_nonneg_right hn_lo hAτ_pos.le
    rw [hr_eq] at hmul
    have hsimp : 1 / τ * (A * Real.sqrt τ) = A / Real.sqrt τ := by
      field_simp [hτpos.ne', hsqrtτ.ne']
      linarith [hsqrtτ_sq]
    linarith
  let p₁ := automorphZPow f u v hdet n (x, y)
  let s : ℤ := if 0 ≤ p₁.2 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    dsimp only [s]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hs_sq : s * s = 1 := by
    rcases hs with h | h <;> rw [h] <;> decide
  have habs_s : |(s : ℝ)| = 1 := by
    rcases hs with h | h <;> rw [h] <;> norm_num
  let x₀ : ℤ := s * p₁.1
  let y₀ : ℤ := s * p₁.2
  have hy₀ : 0 ≤ y₀ := by
    dsimp only [y₀, s]
    split_ifs with h
    · omega
    · omega
  have hxy_orb : (x, y) =
      (s * (automorphZPow f u v hdet (-n) (x₀, y₀)).1,
        s * (automorphZPow f u v hdet (-n) (x₀, y₀)).2) := by
    have hmul := automorphZPow_pair_mul f u v hdet (-n) s p₁.1 p₁.2
    have hinv : automorphZPow f u v hdet (-n) (p₁.1, p₁.2) = (x, y) := by
      change automorphZPow f u v hdet (-n) (automorphZPow f u v hdet n (x, y)) = (x, y)
      exact automorphZPow_neg_apply f u v hdet n (x, y)
    change (x, y) =
      (s * (automorphZPow f u v hdet (-n) (s * p₁.1, s * p₁.2)).1,
        s * (automorphZPow f u v hdet (-n) (s * p₁.1, s * p₁.2)).2)
    rw [hmul, hinv]
    ext <;> dsimp <;> rw [← mul_assoc, hs_sq, one_mul]
  have heval₀ : f.eval x₀ y₀ = m := by
    have h1 : f.eval x₀ y₀ = (s * s) * f.eval p₁.1 p₁.2 := by
      dsimp only [x₀, y₀]
      simp only [eval_def]
      ring
    rw [h1, hs_sq, one_mul]
    exact (eval_automorphZPow f u v hdet n (x, y)).trans hxy
  let g₀ := formEmbed f x₀ y₀
  let g₀' := formEmbedConj f x₀ y₀
  have hg₀_eq : g₀ = (s : ℝ) * (τ ^ n * g) := by
    change formEmbed f (s * p₁.1) (s * p₁.2) = (s : ℝ) * (τ ^ n * g)
    rw [formEmbed_mul_pair, formEmbed_automorphZPow hΔle]
  have habs_g₀ : |g₀| = |g| * τ ^ n := by
    rw [hg₀_eq, abs_mul, habs_s, one_mul, abs_mul, abs_of_pos (zpow_pos hτpos n), mul_comm]
  have hg₀_lo : A / Real.sqrt τ ≤ |g₀| := by rwa [habs_g₀]
  have hg₀_hi : |g₀| ≤ A * Real.sqrt τ := by rwa [habs_g₀]
  have hg₀_prod : g₀ * g₀' = (f.a : ℝ) * (m : ℝ) := by
    have h := formEmbed_mul_formEmbedConj hΔle x₀ y₀
    rw [heval₀] at h
    exact h
  have hg₀_sub : g₀ - g₀' = (y₀ : ℝ) * Real.sqrt (f.discrim : ℝ) :=
    formEmbed_sub_formEmbedConj f x₀ y₀
  have hg₀_le : g₀' ≤ g₀ := by
    have hyR : (0 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀
    have hnn : 0 ≤ (y₀ : ℝ) * Real.sqrt (f.discrim : ℝ) := mul_nonneg hyR hsqrtΔ.le
    linarith
  have hsqrt_comb : A * Real.sqrt τ / Real.sqrt (f.discrim : ℝ) =
      Real.sqrt (|(f.a * m : ℝ)| * τ / (f.discrim : ℝ)) := by
    rw [Real.sqrt_div (mul_nonneg habs_am.le hτpos.le), Real.sqrt_mul habs_am.le]
  refine ⟨s, -n, x₀, y₀, hs, hxy_orb, heval₀, hy₀, ?_, ?_⟩
  · intro ham_pos
    have ham_posR : (0 : ℝ) < (f.a * m : ℝ) := by exact_mod_cast ham_pos
    have hprod_eq : g₀ * g₀' = A ^ 2 := by
      rw [hg₀_prod, hAsq, abs_of_pos ham_posR]
    have hsub_le := sub_le_of_prod_pos hApos hτpos hg₀_lo hg₀_hi hprod_eq
    rw [hg₀_sub] at hsub_le
    change (y₀ : ℝ) ≤ Real.sqrt (|(f.a * m : ℝ)| * τ / (f.discrim : ℝ)) * (1 - 1 / τ)
    rw [← hsqrt_comb]
    have hdiv := (le_div_iff₀ hsqrtΔ).mpr hsub_le
    linarith [show A * Real.sqrt τ * (1 - 1 / τ) / Real.sqrt (f.discrim : ℝ) =
      A * Real.sqrt τ / Real.sqrt (f.discrim : ℝ) * (1 - 1 / τ) by ring]
  · intro ham_neg
    have ham_negR : (f.a * m : ℝ) < 0 := by exact_mod_cast ham_neg
    have hprod_eq : g₀ * g₀' = -A ^ 2 := by
      rw [hg₀_prod, hAsq, abs_of_neg ham_negR, neg_neg]
    have hsub_le := sub_le_of_prod_neg hApos hτpos hg₀_lo hg₀_hi hg₀_le hprod_eq
    rw [hg₀_sub] at hsub_le
    change (y₀ : ℝ) ≤ Real.sqrt (|(f.a * m : ℝ)| * τ / (f.discrim : ℝ)) * (1 + 1 / τ)
    rw [← hsqrt_comb]
    have hdiv := (le_div_iff₀ hsqrtΔ).mpr hsub_le
    linarith [show A * Real.sqrt τ * (1 + 1 / τ) / Real.sqrt (f.discrim : ℝ) =
      A * Real.sqrt τ / Real.sqrt (f.discrim : ℝ) * (1 + 1 / τ) by ring]

/-- Pure-integer squared orbit-representative bound for arbitrary indefinite binary quadratic forms:
squaring `exists_orbit_rep_of_eval_eq` and using `τ + 1 / τ = (automorphMatrix f u v).trace` gives
`f.discrim * y₀ ^ 2 ≤ (f.a * m) * ((automorphMatrix f u v).trace - 2)` when `0 < f.a * m`, and
`f.discrim * y₀ ^ 2 ≤ -(f.a * m) * ((automorphMatrix f u v).trace + 2)` when `f.a * m < 0`. -/
theorem exists_orbit_rep_sq_bound_of_eval_eq (f : BinaryQuadraticForm ℤ) (ha : f.a ≠ 0)
    (hΔ : 0 < f.discrim) {u v : ℤ} (hdet : (automorphMatrix f u v).det = 1)
    (hτ : 1 < orderEmbed f.discrim u v) {m : ℤ} (hm : m ≠ 0) {x y : ℤ} (hxy : f.eval x y = m) :
    ∃ s k x₀ y₀ : ℤ,
      (s = 1 ∨ s = -1) ∧
      (x, y) = (s * (automorphZPow f u v hdet k (x₀, y₀)).1,
        s * (automorphZPow f u v hdet k (x₀, y₀)).2) ∧
      f.eval x₀ y₀ = m ∧
      0 ≤ y₀ ∧
      (0 < f.a * m →
        f.discrim * y₀ ^ 2 ≤ (f.a * m) * ((automorphMatrix f u v).trace - 2)) ∧
      (f.a * m < 0 →
        f.discrim * y₀ ^ 2 ≤ (-(f.a * m)) * ((automorphMatrix f u v).trace + 2)) := by
  obtain ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, hpos, hneg⟩ :=
    exists_orbit_rep_of_eval_eq f ha hΔ hdet hτ hm hxy
  let τ := orderEmbed f.discrim u v
  have hτpos : 0 < τ := lt_trans zero_lt_one hτ
  have hΔpos : (0 : ℝ) < (f.discrim : ℝ) := by exact_mod_cast hΔ
  have hprod : τ * orderEmbedConj f.discrim u v = 1 := by
    rw [orderEmbed_mul_orderEmbedConj hΔ.le, hdet, Int.cast_one]
  have hconj : orderEmbedConj f.discrim u v = 1 / τ := by
    rw [one_div, eq_inv_of_mul_eq_one_right hprod]
  have htr : τ + 1 / τ = ((automorphMatrix f u v).trace : ℝ) := by
    rw [← hconj, orderEmbed_add_orderEmbedConj]
  have hyR : (0 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀
  refine ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, ?_, ?_⟩
  · intro ham
    have hamR : (0 : ℝ) < (f.a * m : ℝ) := by exact_mod_cast ham
    have hbd : (y₀ : ℝ) ≤ Real.sqrt (|(f.a * m : ℝ)| * τ / (f.discrim : ℝ)) * (1 - 1 / τ) :=
      hpos ham
    have hsq := pow_le_pow_left₀ hyR hbd 2
    rw [mul_pow, Real.sq_sqrt (by positivity), abs_of_pos hamR] at hsq
    have hid : (f.a * m : ℝ) * τ / (f.discrim : ℝ) * (1 - 1 / τ) ^ 2 =
        (f.a * m : ℝ) * (τ + 1 / τ - 2) / (f.discrim : ℝ) := by
      field_simp [hτpos.ne', hΔpos.ne']
      ring
    rw [hid, htr] at hsq
    have hmul : (f.discrim : ℝ) * (y₀ : ℝ) ^ 2 ≤
        (f.a * m : ℝ) * (((automorphMatrix f u v).trace : ℝ) - 2) := by
      have := mul_le_mul_of_nonneg_left hsq hΔpos.le
      rwa [mul_div_cancel₀ _ hΔpos.ne'] at this
    exact_mod_cast hmul
  · intro ham
    have hamR : (f.a * m : ℝ) < 0 := by exact_mod_cast ham
    have hbd : (y₀ : ℝ) ≤ Real.sqrt (|(f.a * m : ℝ)| * τ / (f.discrim : ℝ)) * (1 + 1 / τ) :=
      hneg ham
    have hsq := pow_le_pow_left₀ hyR hbd 2
    rw [mul_pow, Real.sq_sqrt (by positivity), abs_of_neg hamR] at hsq
    have hid : -(f.a * m : ℝ) * τ / (f.discrim : ℝ) * (1 + 1 / τ) ^ 2 =
        -(f.a * m : ℝ) * (τ + 1 / τ + 2) / (f.discrim : ℝ) := by
      field_simp [hτpos.ne', hΔpos.ne']
      ring
    rw [hid, htr] at hsq
    have hmul : (f.discrim : ℝ) * (y₀ : ℝ) ^ 2 ≤
        -(f.a * m : ℝ) * (((automorphMatrix f u v).trace : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left hsq hΔpos.le
      rwa [mul_div_cancel₀ _ hΔpos.ne'] at this
    exact_mod_cast hmul

/-- Completing the square for any binary quadratic form over a commutative ring:
`4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2`. -/
theorem four_mul_a_mul_eval_eq_sq_sub {R : Type*} [CommRing R]
    (f : BinaryQuadraticForm R) (x y : R) :
    4 * f.a * f.eval x y = (2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2 := by
  simp only [eval_def, discrim_def, _root_.discrim]
  ring

/-- When `f.a ≠ 0` over `ℤ`, `f.eval x y = m` holds if and only if
`(2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2 = 4 * f.a * m`. -/
theorem eval_eq_iff_sq_eq_of_ne_zero {f : BinaryQuadraticForm ℤ} (ha : f.a ≠ 0) {x y m : ℤ} :
    f.eval x y = m ↔ (2 * f.a * x + f.b * y) ^ 2 - f.discrim * y ^ 2 = 4 * f.a * m := by
  rw [← four_mul_a_mul_eval_eq_sq_sub]
  have h4a : 4 * f.a ≠ 0 := by omega
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ h4a h⟩

end OrbitBounds

/-! ### Diagonal Pell specialization -/

section DiagonalPell

/-- The discriminant of the diagonal form `⟨a, 0, -1⟩` is `4 * a`. -/
@[simp, grind =]
theorem discrim_diag (a : ℤ) : (⟨a, 0, -1⟩ : BinaryQuadraticForm ℤ).discrim = 4 * a := by
  simp [discrim_def, _root_.discrim]

/-- The determinant of `automorphMatrix ⟨a, 0, -1⟩ u v` equals `u ^ 2 - a * v ^ 2`. -/
@[simp, grind =]
theorem det_automorphMatrix_diag (a u v : ℤ) :
    (automorphMatrix ⟨a, 0, -1⟩ u v).det = u ^ 2 - a * v ^ 2 := by
  have h0 : (⟨a, 0, -1⟩ : BinaryQuadraticForm ℤ).discrim % 4 = 0 := by
    rw [discrim_diag]
    omega
  rw [det_automorphMatrix_of_emod_four_eq_zero h0, discrim_diag,
    Int.mul_ediv_cancel_left a (by decide : (4 : ℤ) ≠ 0)]

/-- The real order embedding `orderEmbed (⟨a, 0, -1⟩.discrim) u v` equals
`(u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ)`. -/
theorem orderEmbed_diag (a u v : ℤ) :
    orderEmbed (⟨a, 0, -1⟩ : BinaryQuadraticForm ℤ).discrim u v =
      (u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ) := by
  have h0 : (⟨a, 0, -1⟩ : BinaryQuadraticForm ℤ).discrim % 4 = 0 := by
    rw [discrim_diag]
    omega
  rw [orderEmbed_of_emod_four_eq_zero h0, discrim_diag]
  have hsqrt : Real.sqrt ((4 * a : ℤ) : ℝ) / 2 = Real.sqrt (a : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsqrt]

/-- Explicit coordinate formula for `automorphStep` on the diagonal form `⟨a, 0, -1⟩`. -/
@[simp, grind =]
theorem automorphStep_diag (a u v : ℤ) (p : ℤ × ℤ) :
    automorphStep ⟨a, 0, -1⟩ u v p = (p.1 * u + p.2 * v, p.1 * (a * v) + p.2 * u) := by
  have h0 : (⟨a, 0, -1⟩ : BinaryQuadraticForm ℤ).discrim % 4 = 0 := by
    rw [discrim_diag]
    omega
  ext <;> simp [automorphStep_fst, automorphStep_snd,
    automorphMatrix_apply_zero_zero_of_emod_four_eq_zero h0,
    automorphMatrix_apply_one_one_of_emod_four_eq_zero h0]

/-- Diagonal Pell orbit-representative theorem: for `a > 0`, `m ≠ 0`, and a norm-one Pell unit
`(u, v)` with `u ^ 2 - a * v ^ 2 = 1` and `τ = u + v √a > 1`, every integer solution `(x, y)` of
`a * x ^ 2 - y ^ 2 = m` lies in the signed `automorphZPow`-orbit of a solution `(x₀, y₀)` with
`0 ≤ y₀`, satisfying the pure-integer squared bounds `2 * y₀ ^ 2 ≤ m * (u - 1)` (when `m > 0`)
and `2 * y₀ ^ 2 ≤ (-m) * (u + 1)` (when `m < 0`), together with the sharp real bounds. -/
theorem exists_diag_pell_orbit_rep {a u v m x y : ℤ} (ha : 0 < a) (hm : m ≠ 0)
    (huv : u ^ 2 - a * v ^ 2 = 1)
    (hτ : 1 < (u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ))
    (hxy : a * x ^ 2 - y ^ 2 = m) :
    ∃ s k x₀ y₀ : ℤ,
      (s = 1 ∨ s = -1) ∧
      (x, y) =
        (s * (automorphZPow ⟨a, 0, -1⟩ u v ((det_automorphMatrix_diag a u v).trans huv)
            k (x₀, y₀)).1,
          s * (automorphZPow ⟨a, 0, -1⟩ u v ((det_automorphMatrix_diag a u v).trans huv)
            k (x₀, y₀)).2) ∧
      a * x₀ ^ 2 - y₀ ^ 2 = m ∧
      0 ≤ y₀ ∧
      (0 < m → 2 * y₀ ^ 2 ≤ m * (u - 1)) ∧
      (m < 0 → 2 * y₀ ^ 2 ≤ (-m) * (u + 1)) ∧
      (0 < m →
        (y₀ : ℝ) ≤
          Real.sqrt ((m : ℝ) * ((u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ)) / 4) *
            (1 - 1 / ((u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ)))) ∧
      (m < 0 →
        (y₀ : ℝ) ≤
          Real.sqrt ((-m : ℝ) * ((u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ)) / 4) *
            (1 + 1 / ((u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ)))) := by
  let f : BinaryQuadraticForm ℤ := ⟨a, 0, -1⟩
  have hfa : f.a ≠ 0 := by change a ≠ 0; omega
  have hΔ : 0 < f.discrim := by rw [discrim_diag]; omega
  have h0 : f.discrim % 4 = 0 := by rw [discrim_diag]; omega
  have hdet : (automorphMatrix f u v).det = 1 := (det_automorphMatrix_diag a u v).trans huv
  have hτ_eq : orderEmbed f.discrim u v = (u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ) :=
    orderEmbed_diag a u v
  have hτ' : 1 < orderEmbed f.discrim u v := by rwa [hτ_eq]
  have hxy' : f.eval x y = m := by
    dsimp only [f]
    rw [eval_mk]
    linarith
  obtain ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, hreal_pos, hreal_neg⟩ :=
    exists_orbit_rep_of_eval_eq f hfa hΔ hdet hτ' hm hxy'
  have heval' : a * x₀ ^ 2 - y₀ ^ 2 = m := by
    dsimp only [f] at heval
    rw [eval_mk] at heval
    linarith
  let τ := (u : ℝ) + (v : ℝ) * Real.sqrt (a : ℝ)
  have hτpos : 0 < τ := lt_trans zero_lt_one hτ
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have htr : τ + 1 / τ = 2 * (u : ℝ) := by
    have hprod : τ * orderEmbedConj f.discrim u v = 1 := by
      have hp := orderEmbed_mul_orderEmbedConj hΔ.le u v
      rw [hτ_eq, hdet, Int.cast_one] at hp
      exact hp
    have hconj : orderEmbedConj f.discrim u v = 1 / τ := by
      rw [one_div, eq_inv_of_mul_eq_one_right hprod]
    have hadd := orderEmbed_add_orderEmbedConj f u v
    rw [hτ_eq, hconj, trace_automorphMatrix_of_emod_four_eq_zero h0] at hadd
    simpa only [Int.cast_mul, Int.cast_ofNat] using hadd
  have hyR : (0 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀
  have hreal_pos' : 0 < m → (y₀ : ℝ) ≤ Real.sqrt ((m : ℝ) * τ / 4) * (1 - 1 / τ) := by
    intro hmpos
    have ham : 0 < f.a * m := mul_pos ha hmpos
    have hbd := hreal_pos ham
    rw [hτ_eq, discrim_diag] at hbd
    have hsimp : |(f.a : ℝ) * (m : ℝ)| * τ / ((4 * a : ℤ) : ℝ) = (m : ℝ) * τ / 4 := by
      have hamR : (0 : ℝ) < (a : ℝ) * (m : ℝ) := mul_pos haR (by exact_mod_cast hmpos)
      dsimp only [f]
      rw [Int.cast_mul, Int.cast_ofNat, abs_of_pos hamR]
      field_simp [haR.ne']
    rwa [hsimp] at hbd
  have hreal_neg' : m < 0 → (y₀ : ℝ) ≤ Real.sqrt (-(m : ℝ) * τ / 4) * (1 + 1 / τ) := by
    intro hmneg
    have ham : f.a * m < 0 := mul_neg_of_pos_of_neg ha hmneg
    have hbd := hreal_neg ham
    rw [hτ_eq, discrim_diag] at hbd
    have hsimp : |(f.a : ℝ) * (m : ℝ)| * τ / ((4 * a : ℤ) : ℝ) = -(m : ℝ) * τ / 4 := by
      have hamR : (a : ℝ) * (m : ℝ) < 0 := mul_neg_of_pos_of_neg haR (by exact_mod_cast hmneg)
      dsimp only [f]
      rw [Int.cast_mul, Int.cast_ofNat, abs_of_neg hamR]
      field_simp [haR.ne']
    rwa [hsimp] at hbd
  refine ⟨s, k, x₀, y₀, hs, horb, heval', hy₀, ?_, ?_, hreal_pos', hreal_neg'⟩
  · intro hmpos
    have hbd := hreal_pos' hmpos
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hsq := pow_le_pow_left₀ hyR hbd 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hid : (m : ℝ) * τ / 4 * (1 - 1 / τ) ^ 2 = (m : ℝ) * (τ + 1 / τ - 2) / 4 := by
      field_simp [hτpos.ne']
      ring
    rw [hid, htr] at hsq
    have h2 : 2 * (y₀ : ℝ) ^ 2 ≤ (m : ℝ) * ((u : ℝ) - 1) := by linarith
    exact_mod_cast h2
  · intro hmneg
    have hbd := hreal_neg' hmneg
    have hmR : (0 : ℝ) < -(m : ℝ) := by
      have : (m : ℝ) < 0 := by exact_mod_cast hmneg
      linarith
    have hsq := pow_le_pow_left₀ hyR hbd 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hid : -(m : ℝ) * τ / 4 * (1 + 1 / τ) ^ 2 = -(m : ℝ) * (τ + 1 / τ + 2) / 4 := by
      field_simp [hτpos.ne']
      ring
    rw [hid, htr] at hsq
    have h2 : 2 * (y₀ : ℝ) ^ 2 ≤ -(m : ℝ) * ((u : ℝ) + 1) := by linarith
    exact_mod_cast h2

end DiagonalPell

/-! ### Concrete positive and negative benchmark witnesses -/

section Witnesses

private theorem three_add_sqrt_eight_gt_one :
    1 < ((3 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt ((8 : ℤ) : ℝ) := by
  have h : (0 : ℝ) ≤ ((1 : ℤ) : ℝ) * Real.sqrt ((8 : ℤ) : ℝ) := by positivity
  have h3 : (1 : ℝ) < ((3 : ℤ) : ℝ) := by norm_num
  linarith

private theorem three_add_two_sqrt_two_gt_one :
    1 < ((3 : ℤ) : ℝ) + ((2 : ℤ) : ℝ) * Real.sqrt ((2 : ℤ) : ℝ) := by
  have h : (0 : ℝ) ≤ ((2 : ℤ) : ℝ) * Real.sqrt ((2 : ℤ) : ℝ) := by positivity
  have h3 : (1 : ℝ) < ((3 : ℤ) : ℝ) := by norm_num
  linarith

/-- Concrete Pell orbit witness for `8 * x ^ 2 - y ^ 2 = -9` with unit `(u, v) = (3, 1)`:
every integer solution has a signed orbit representative `(x₀, y₀)` with `0 ≤ y₀ ≤ 4`. -/
theorem exists_orbit_rep_eight_neg_nine {x y : ℤ} (hxy : 8 * x ^ 2 - y ^ 2 = -9) :
    ∃ s k x₀ y₀ : ℤ,
      (s = 1 ∨ s = -1) ∧
      (x, y) =
        (s * (automorphZPow ⟨8, 0, -1⟩ 3 1 (by simp) k (x₀, y₀)).1,
          s * (automorphZPow ⟨8, 0, -1⟩ 3 1 (by simp) k (x₀, y₀)).2) ∧
      8 * x₀ ^ 2 - y₀ ^ 2 = -9 ∧
      0 ≤ y₀ ∧ y₀ ≤ 4 := by
  obtain ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, _, hneg, _, _⟩ :=
    exists_diag_pell_orbit_rep (a := 8) (u := 3) (v := 1) (m := -9)
      (by decide) (by decide) (by decide) three_add_sqrt_eight_gt_one hxy
  have hsq : 2 * y₀ ^ 2 ≤ 36 := by simpa using hneg (by decide)
  exact ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, by nlinarith⟩

/-- Concrete Pell orbit witness for `8 * x ^ 2 - y ^ 2 = 7` with unit `(u, v) = (3, 1)`:
every integer solution has a signed orbit representative `(x₀, y₀)` with `0 ≤ y₀ ≤ 2`. -/
theorem exists_orbit_rep_eight_seven {x y : ℤ} (hxy : 8 * x ^ 2 - y ^ 2 = 7) :
    ∃ s k x₀ y₀ : ℤ,
      (s = 1 ∨ s = -1) ∧
      (x, y) =
        (s * (automorphZPow ⟨8, 0, -1⟩ 3 1 (by simp) k (x₀, y₀)).1,
          s * (automorphZPow ⟨8, 0, -1⟩ 3 1 (by simp) k (x₀, y₀)).2) ∧
      8 * x₀ ^ 2 - y₀ ^ 2 = 7 ∧
      0 ≤ y₀ ∧ y₀ ≤ 2 := by
  obtain ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, hpos, _, _, _⟩ :=
    exists_diag_pell_orbit_rep (a := 8) (u := 3) (v := 1) (m := 7)
      (by decide) (by decide) (by decide) three_add_sqrt_eight_gt_one hxy
  have hsq : 2 * y₀ ^ 2 ≤ 14 := by simpa using hpos (by decide)
  exact ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, by nlinarith⟩

/-- Concrete Pell orbit witness for `2 * x ^ 2 - y ^ 2 = -7` with unit `(u, v) = (3, 2)`:
every integer solution has a signed orbit representative `(x₀, y₀)` with `0 ≤ y₀ ≤ 3`. -/
theorem exists_orbit_rep_two_neg_seven {x y : ℤ} (hxy : 2 * x ^ 2 - y ^ 2 = -7) :
    ∃ s k x₀ y₀ : ℤ,
      (s = 1 ∨ s = -1) ∧
      (x, y) =
        (s * (automorphZPow ⟨2, 0, -1⟩ 3 2 (by simp) k (x₀, y₀)).1,
          s * (automorphZPow ⟨2, 0, -1⟩ 3 2 (by simp) k (x₀, y₀)).2) ∧
      2 * x₀ ^ 2 - y₀ ^ 2 = -7 ∧
      0 ≤ y₀ ∧ y₀ ≤ 3 := by
  obtain ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, _, hneg, _, _⟩ :=
    exists_diag_pell_orbit_rep (a := 2) (u := 3) (v := 2) (m := -7)
      (by decide) (by decide) (by decide) three_add_two_sqrt_two_gt_one hxy
  have hsq : 2 * y₀ ^ 2 ≤ 28 := by simpa using hneg (by decide)
  exact ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, by nlinarith⟩

/-- Concrete Pell orbit witness for `2 * x ^ 2 - y ^ 2 = 9` with unit `(u, v) = (3, 2)`:
every integer solution has a signed orbit representative `(x₀, y₀)` with `0 ≤ y₀ ≤ 3`. -/
theorem exists_orbit_rep_two_nine {x y : ℤ} (hxy : 2 * x ^ 2 - y ^ 2 = 9) :
    ∃ s k x₀ y₀ : ℤ,
      (s = 1 ∨ s = -1) ∧
      (x, y) =
        (s * (automorphZPow ⟨2, 0, -1⟩ 3 2 (by simp) k (x₀, y₀)).1,
          s * (automorphZPow ⟨2, 0, -1⟩ 3 2 (by simp) k (x₀, y₀)).2) ∧
      2 * x₀ ^ 2 - y₀ ^ 2 = 9 ∧
      0 ≤ y₀ ∧ y₀ ≤ 3 := by
  obtain ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, hpos, _, _, _⟩ :=
    exists_diag_pell_orbit_rep (a := 2) (u := 3) (v := 2) (m := 9)
      (by decide) (by decide) (by decide) three_add_two_sqrt_two_gt_one hxy
  have hsq : 2 * y₀ ^ 2 ≤ 18 := by simpa using hpos (by decide)
  exact ⟨s, k, x₀, y₀, hs, horb, heval, hy₀, by nlinarith⟩

/-- Positive odd-discriminant (`Δ = 5 ≡ 1 mod 4`) witness: for `f = ⟨1, 1, -1⟩` and
`(u, v) = (1, 1)`, `automorphMatrix f 1 1` has determinant `1`, `automorphStep f 1 1 (1, 0) =
(1, 1)`, and `f.eval` is preserved. -/
theorem det_automorphMatrix_discrim_five_unit :
    (automorphMatrix ⟨1, 1, -1⟩ 1 1).det = 1 ∧
      automorphStep ⟨1, 1, -1⟩ 1 1 (1, 0) = (1, 1) ∧
      (⟨1, 1, -1⟩ : BinaryQuadraticForm ℤ).eval 1 1 =
        (⟨1, 1, -1⟩ : BinaryQuadraticForm ℤ).eval 1 0 := by
  have h1 : (⟨1, 1, -1⟩ : BinaryQuadraticForm ℤ).discrim % 4 = 1 := by
    norm_num [discrim_def, _root_.discrim]
  refine ⟨?_, ?_, by norm_num [eval_mk]⟩
  · rw [det_automorphMatrix_of_emod_four_eq_one h1]
    norm_num [discrim_def, _root_.discrim]
  · ext <;> simp [automorphStep_fst, automorphStep_snd,
      automorphMatrix_apply_zero_zero_of_emod_four_eq_one h1,
      automorphMatrix_apply_one_one_of_emod_four_eq_one h1]

/-- Negative witness (`det = -1 ≠ 1`) at odd discriminant `Δ = 5`: for `f = ⟨1, 1, -1⟩` and
`(u, v) = (1, 2)` (corresponding to `1 + 2 * (1 + √5) / 2 = 2 + √5` of norm `-1`),
`(automorphMatrix f 1 2).det = -1 ≠ 1` and `automorphStep f 1 2` negates the represented value at
`(1, 0)`. -/
theorem det_automorphMatrix_discrim_five_neg_one :
    (automorphMatrix ⟨1, 1, -1⟩ 1 2).det = -1 ∧
      (automorphMatrix ⟨1, 1, -1⟩ 1 2).det ≠ 1 ∧
      (⟨1, 1, -1⟩ : BinaryQuadraticForm ℤ).eval
          (automorphStep ⟨1, 1, -1⟩ 1 2 (1, 0)).1
          (automorphStep ⟨1, 1, -1⟩ 1 2 (1, 0)).2 = -1 := by
  have h1 : (⟨1, 1, -1⟩ : BinaryQuadraticForm ℤ).discrim % 4 = 1 := by
    norm_num [discrim_def, _root_.discrim]
  have hdet : (automorphMatrix ⟨1, 1, -1⟩ 1 2).det = -1 := by
    rw [det_automorphMatrix_of_emod_four_eq_one h1]
    norm_num [discrim_def, _root_.discrim]
  refine ⟨hdet, by omega, ?_⟩
  rw [eval_automorphStep, hdet]
  norm_num [eval_mk]

end Witnesses

end BinaryQuadraticForm

namespace TauCeti.BinaryQuadraticForm
-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
export _root_.BinaryQuadraticForm (rowMulMat rowMulMat_def rowMulMat_fst rowMulMat_snd rowMulMat_one
  rowMulMat_mul rowMulMat_neg rowMulMat_neg_matrix rowMulMat_smul rowMulMat_pair_mul
  automorphMatrix automorphMatrix_def automorphMatrix_apply_zero_one automorphMatrix_apply_one_zero
  automorphMatrix_apply_zero_zero_of_emod_four_eq_zero
  automorphMatrix_apply_one_one_of_emod_four_eq_zero
  automorphMatrix_apply_zero_zero_of_emod_four_eq_one
  automorphMatrix_apply_one_one_of_emod_four_eq_one automorphMatrix_one_zero
  det_automorphMatrix_of_emod_four_eq_zero det_automorphMatrix_of_emod_four_eq_one
  trace_automorphMatrix_of_emod_four_eq_zero trace_automorphMatrix_of_emod_four_eq_one
  automorphStep automorphStep_def automorphStep_fst automorphStep_snd eval_automorphStep
  automorphOrderElem automorphOrderElem_def automorphOrderElem_re automorphOrderElem_im
  norm_automorphOrderElem algebraNorm_equivToSubalgebra_automorphOrderElem
  automorphOrderElem_mem_unitary_iff formEmbed formEmbed_def formEmbedConj formEmbedConj_def
  orderEmbed orderEmbed_def orderEmbed_of_emod_four_eq_zero orderEmbed_of_emod_four_eq_one
  orderEmbedConj orderEmbedConj_def orderEmbedConj_of_emod_four_eq_zero
  orderEmbedConj_of_emod_four_eq_one formEmbed_mul_pair formEmbedConj_mul_pair
  formEmbed_mul_formEmbedConj formEmbed_sub_formEmbedConj formEmbed_automorphStep
  formEmbedConj_automorphStep orderEmbed_mul_orderEmbedConj orderEmbed_add_orderEmbedConj
  automorphSL automorphSL_def coe_automorphSL automorphZPow automorphZPow_def automorphZPow_zero
  automorphZPow_one automorphZPow_add automorphZPow_neg_apply automorphZPow_apply_neg
  automorphZPow_pair_mul eval_automorphZPow formEmbed_automorphZPow formEmbedConj_automorphZPow
  exists_orbit_rep_of_eval_eq exists_orbit_rep_sq_bound_of_eval_eq four_mul_a_mul_eval_eq_sq_sub
  eval_eq_iff_sq_eq_of_ne_zero discrim_diag det_automorphMatrix_diag orderEmbed_diag
  automorphStep_diag exists_diag_pell_orbit_rep exists_orbit_rep_eight_neg_nine
  exists_orbit_rep_eight_seven exists_orbit_rep_two_neg_seven exists_orbit_rep_two_nine
  det_automorphMatrix_discrim_five_unit det_automorphMatrix_discrim_five_neg_one)
end TauCeti.BinaryQuadraticForm
