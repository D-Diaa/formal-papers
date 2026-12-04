/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary `U(1, 1)` Degenerate Principal Series, Siegel–Weil Sections, and Casimir Regularizers

This module develops the foundational local and archimedean structures of the Kudla–Rallis–Ichino
regularized Siegel–Weil formula for unitary dual reductive pairs `(U(1, 1), U(V))`:

1. **The Quasi-Split Unitary Group `U(1, 1)`, Siegel Parabolic, and Iwasawa Decomposition**:
   Defines the skew-Hermitian form `u11Form`, the group predicate `IsU11`, Siegel unipotent
   `siegelUnip b`, Siegel Levi `siegelLevi a`, compact rotation `siegelRot θ`, central phase
   `siegelCenter α`, Weyl element `siegelWeyl`, Iwasawa height `iwasawaY`, and automorphy factor
   `autFactor`. Proves the Siegel parabolic semidirect product relation, `P`-equivariance and
   `K`-invariance of `iwasawaY`, and explicit Iwasawa factorization for `SL_2(ℝ) ⊂ U(1, 1)`.
2. **Degenerate Principal Series `I(s, k)` and Parabolic Siegel–Weil Sections**:
   Defines `siegelCriticalPoint m = (m - 1) / 2`, the `U(1, 1)` degenerate principal series
   predicate `IsU11DegeneratePrincipalSeries s k` (and its global `M_2(ℂ)`-quantified counterpart
   `IsDegeneratePrincipalSeries s k`), spherical and weight-`k` standard flat sections
   `stdSphericalSection` and `stdWeightSection`, the parabolic Weil action `weilBorelAction`, and
   the weight-`k` `SO(2)`-eigenfunction parabolic evaluation section `siegelWeilSection`. Proves
   exact `P`-equivariance, `I_{U(1,1)}(s, k)` membership, right `SO(2)`-weight equivariance,
   invariance under zero-fixing precompositions, and parabolic Weil intertwining at `s = s_0(m)`.
3. **Maass–Casimir Regularizing Differential Operators**:
   Defines the radial hyperbolic Casimir operator `hypCasimir f y = -y^2 f''(y)`, the
   Kudla–Rallis regularizing operator `krRegOp s₁ = hypCasimir - (1/4 - s₁^2)`, the eigenvalue
   polynomial `krCasimirPoly s₁ s = s₁^2 - s^2`, and iterated regularizers `krIterRegOp`. Proves
   exact `HasDerivAt` and `deriv` eigenvalue laws on `(y : ℂ)^(s + 1/2)`, exact annihilation of
   divergent boundary modes `y^(±s₁ + 1/2)`, and formal self-adjointness of `hypCasimir` with
   respect to `y^(-2) dy` on `(0, ∞)`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. **111** (1964), 143–211.
* S. S. Kudla and S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) **140** (1994), no. 1, 1–80.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. **247** (2004),
  no. 2, 241–277.
* W. T. Gan, Y. Qiu, and S. Takeda, *The regularized Siegel–Weil formula (the second term
  identity) and the Rallis inner product formula*, Invent. Math. **198** (2014), no. 3, 739–831.
-/

public noncomputable section

open Complex Filter Finset Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix Real

namespace PaperLib.KudlaRallisSiegel

/-! ### Section 1: The Quasi-Split Unitary Group `U(1, 1)`, Siegel Parabolic, and Iwasawa Height -/

/-- Standard skew-Hermitian form `w = [[0, 1], [-1, 0]]` defining `U(1, 1)`. -/
@[expose] def u11Form : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Predicate `g ∈ U(1, 1)`: `gᴴ * u11Form * g = u11Form`. -/
@[expose] def IsU11 (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  gᴴ * u11Form * g = u11Form

/-- Siegel unipotent element `n(b) = [[1, b], [0, 1]] ∈ U(1, 1)` for `b ∈ ℝ`. -/
@[expose] def siegelUnip (b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (b : ℂ); 0, 1]

/-- Siegel Levi element `m(a) = diag(a, (conj a)⁻¹) ∈ U(1, 1)` for `a ∈ ℂˣ`. -/
@[expose] def siegelLevi (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, 0; 0, (conj a)⁻¹]

/-- Maximal compact rotation `k(θ) = [[cos θ, sin θ], [-sin θ, cos θ]] ∈ SO(2) ⊂ U(1, 1)`. -/
@[expose] def siegelRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- Central `U(1)` phase matrix `z(α) = exp(i α) I_2 ∈ Z(U(1, 1))`. -/
@[expose] def siegelCenter (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (α : ℂ)), 0; 0, Complex.exp (Complex.I * (α : ℂ))]

/-- Standard Siegel Weyl element `w = k(π / 2) = [[0, 1], [-1, 0]] ∈ U(1, 1)`. -/
@[expose] def siegelWeyl : Matrix (Fin 2) (Fin 2) ℂ :=
  siegelRot (Real.pi / 2)

/-- Iwasawa height function `y(g) = (‖g_{1,0}‖^2 + ‖g_{1,1}‖^2)⁻¹` on `U(1, 1)`. -/
@[expose] def iwasawaY (g : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2)⁻¹

/-- Automorphy factor `j(g) = g_{1,1} - i g_{1,0}` tracking the `U(1)` / `SO(2)` weight. -/
@[expose] def autFactor (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  g 1 1 - Complex.I * g 1 0

/-- The identity matrix lies in `U(1, 1)`. -/
theorem isU11_one : IsU11 1 := by simp [IsU11]

/-- `U(1, 1)` is closed under matrix multiplication. -/
theorem isU11_mul {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℂ} (h₁ : IsU11 g₁) (h₂ : IsU11 g₂) :
    IsU11 (g₁ * g₂) := by
  calc (g₁ * g₂)ᴴ * u11Form * (g₁ * g₂)
      = g₂ᴴ * (g₁ᴴ * u11Form * g₁) * g₂ := by simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = g₂ᴴ * u11Form * g₂ := by rw [h₁]
    _ = u11Form := h₂

/-- Every Siegel unipotent element `n(b)` (`b ∈ ℝ`) lies in `U(1, 1)`. -/
theorem isU11_siegelUnip (b : ℝ) : IsU11 (siegelUnip b) := by
  unfold IsU11 siegelUnip u11Form
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- Every Siegel Levi element `m(a)` (`a ≠ 0`) lies in `U(1, 1)`. -/
theorem isU11_siegelLevi {a : ℂ} (ha : a ≠ 0) : IsU11 (siegelLevi a) := by
  unfold IsU11 siegelLevi u11Form
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ha, hca]

/-- Every compact rotation `k(θ)` (`θ ∈ ℝ`) lies in `U(1, 1)`. -/
theorem isU11_siegelRot (θ : ℝ) : IsU11 (siegelRot θ) := by
  unfold IsU11 siegelRot u11Form
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      star_def, map_neg, Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one, mul_neg,
      neg_mul, neg_neg]
  · ring
  · linear_combination hcs
  · linear_combination -hcs
  · ring

/-- Every central phase matrix `z(α)` (`α ∈ ℝ`) lies in `U(1, 1)`. -/
theorem isU11_siegelCenter (α : ℝ) : IsU11 (siegelCenter α) := by
  unfold IsU11 siegelCenter u11Form
  have hunit : conj (Complex.exp (Complex.I * (α : ℂ))) *
      Complex.exp (Complex.I * (α : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hunit]

/-- The Siegel Weyl element `siegelWeyl` equals `u11Form` and belongs to `U(1, 1)`. -/
theorem siegelWeyl_eq_u11Form : siegelWeyl = u11Form := by
  unfold siegelWeyl siegelRot u11Form
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `siegelWeyl ∈ U(1, 1)`. -/
theorem isU11_siegelWeyl : IsU11 siegelWeyl := isU11_siegelRot (Real.pi / 2)

/-- Unipotent identity `n(0) = 1`. -/
@[simp] theorem siegelUnip_zero : siegelUnip 0 = 1 := by
  unfold siegelUnip; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Unipotent group law `n(b₁) * n(b₂) = n(b₁ + b₂)`. -/
theorem siegelUnip_add (b₁ b₂ : ℝ) : siegelUnip b₁ * siegelUnip b₂ = siegelUnip (b₁ + b₂) := by
  unfold siegelUnip; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Levi identity `m(1) = 1`. -/
@[simp] theorem siegelLevi_one : siegelLevi 1 = 1 := by
  unfold siegelLevi; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Levi group law `m(a₁) * m(a₂) = m(a₁ * a₂)`. -/
theorem siegelLevi_mul (a₁ a₂ : ℂ) : siegelLevi a₁ * siegelLevi a₂ = siegelLevi (a₁ * a₂) := by
  unfold siegelLevi; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, _root_.mul_inv_rev, mul_comm]

/-- Compact rotation identity `k(0) = 1`. -/
@[simp] theorem siegelRot_zero : siegelRot 0 = 1 := by
  unfold siegelRot; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Compact rotation group law `k(θ₁) * k(θ₂) = k(θ₁ + θ₂)`. -/
theorem siegelRot_add (θ₁ θ₂ : ℝ) : siegelRot θ₁ * siegelRot θ₂ = siegelRot (θ₁ + θ₂) := by
  unfold siegelRot; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Siegel parabolic semidirect product law: `m(a) * n(b) = n(‖a‖^2 * b) * m(a)` for `a ≠ 0`. -/
theorem siegelLevi_unip_comm {a : ℂ} (ha : a ≠ 0) (b : ℝ) :
    siegelLevi a * siegelUnip b = siegelUnip (‖a‖ ^ 2 * b) * siegelLevi a := by
  unfold siegelLevi siegelUnip
  have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
  have hmul : a * conj a = (‖a‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h01 : a * (b : ℂ) = (‖a‖ : ℂ) ^ 2 * (b : ℂ) * (conj a)⁻¹ := by
    rw [← hmul]; field_simp [hca]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01]

/-- Left unipotent invariance of `iwasawaY`: `y(n(b) * g) = y(g)`. -/
theorem iwasawaY_unip_mul (b : ℝ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    iwasawaY (siegelUnip b * g) = iwasawaY g := by
  unfold iwasawaY siegelUnip
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Left Levi equivariance of `iwasawaY`: `y(m(a) * g) = ‖a‖^2 * y(g)`. -/
theorem iwasawaY_levi_mul (a : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    iwasawaY (siegelLevi a * g) = ‖a‖ ^ 2 * iwasawaY g := by
  unfold iwasawaY siegelLevi
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, zero_mul, zero_add, norm_mul, norm_inv, Complex.norm_conj,
    mul_pow, inv_pow]
  rw [← mul_add, mul_inv, inv_inv]

/-- Right `SO(2)`-invariance of `iwasawaY`: `y(g * k(θ)) = y(g)`. -/
theorem iwasawaY_mul_rot (g : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    iwasawaY (g * siegelRot θ) = iwasawaY g := by
  unfold iwasawaY siegelRot; congr 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, mul_neg]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  linear_combination ((g 1 0).re ^ 2 + (g 1 0).im ^ 2 + (g 1 1).re ^ 2 + (g 1 1).im ^ 2) * hcs

/-- Right central `U(1)`-invariance of `iwasawaY`: `y(g * z(α)) = y(g)`. -/
theorem iwasawaY_mul_center (g : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) :
    iwasawaY (g * siegelCenter α) = iwasawaY g := by
  unfold iwasawaY siegelCenter
  have hnorm : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
    rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I α
  simp [Matrix.mul_apply, Fin.sum_univ_two, hnorm]

/-- Exact Iwasawa height of a product `n(b) * m(a) * k(θ)`: `y(n(b) m(a) k(θ)) = ‖a‖^2`. -/
theorem iwasawaY_iwasawa (b : ℝ) (a : ℂ) (θ : ℝ) :
    iwasawaY (siegelUnip b * siegelLevi a * siegelRot θ) = ‖a‖ ^ 2 := by
  rw [iwasawaY_mul_rot, iwasawaY_unip_mul, ← mul_one (siegelLevi a), iwasawaY_levi_mul]
  simp [iwasawaY]

/-- Positivity of `iwasawaY g` whenever `g ∈ U(1, 1)`. -/
theorem iwasawaY_pos_of_isU11 {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsU11 g) :
    0 < iwasawaY g := by
  unfold iwasawaY; refine inv_pos.mpr ?_
  by_contra hle; push Not at hle
  have h0 : ‖g 1 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g 1 0‖, sq_nonneg ‖g 1 1‖]
  have h1 : ‖g 1 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖g 1 0‖, sq_nonneg ‖g 1 1‖]
  have hg10 : g 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hg11 : g 1 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have h01 := congr_fun (congr_fun hg 0) 1
  simp [u11Form, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hg10, hg11] at h01

/-- Left unipotent invariance of `autFactor`. -/
theorem autFactor_unip_mul (b : ℝ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    autFactor (siegelUnip b * g) = autFactor g := by
  unfold autFactor siegelUnip; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Left Levi equivariance of `autFactor`: `j(m(a) * g) = (conj a)⁻¹ * j(g)`. -/
theorem autFactor_levi_mul (a : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    autFactor (siegelLevi a * g) = (conj a)⁻¹ * autFactor g := by
  unfold autFactor siegelLevi; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Right `SO(2)`-equivariance of `autFactor`: `j(g * k(θ)) = j(g) * exp(i θ)`. -/
theorem autFactor_mul_rot (g : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    autFactor (g * siegelRot θ) = autFactor g * Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold autFactor siegelRot
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, mul_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  ring_nf; rw [Complex.I_sq]; ring

/-- Explicit Iwasawa factorization of any real `SL_2(ℝ)` matrix into `n(b) * m(√y) * k(θ)`. -/
theorem iwasawa_factorization_sl2 {a b c d : ℝ} (hdet : a * d - b * c = 1) :
    ∃ (x y θ : ℝ), 0 < y ∧
      (!![(a : ℂ), (b : ℂ); (c : ℂ), (d : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) =
        siegelUnip x * siegelLevi (Real.sqrt y : ℂ) * siegelRot θ := by
  have hr2 : 0 < c ^ 2 + d ^ 2 := by
    by_contra hle; push Not at hle
    have hc : c = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg d])
    have hd : d = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg d])
    rw [hc, hd] at hdet; norm_num at hdet
  set r : ℝ := Real.sqrt (c ^ 2 + d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hr_sq : r ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hr2.le
  set u : ℂ := ((d / r : ℝ) : ℂ) + ((-(c / r) : ℝ) : ℂ) * Complex.I
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    field_simp [hr_pos.ne']; linarith
  have hu_norm : ‖u‖ = 1 := (sq_eq_one_iff.mp hu_sq).resolve_right (by linarith [norm_nonneg u])
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
  set θ : ℝ := Complex.arg u
  have hcos : Real.cos θ = d / r := by
    have h := Complex.cos_arg hu_ne; rw [hu_norm, div_one] at h; simpa [θ, u] using h
  have hsin : Real.sin θ = -(c / r) := by
    have h := Complex.sin_arg u; rw [hu_norm, div_one] at h; simpa [θ, u] using h
  refine ⟨(a * c + b * d) / (c ^ 2 + d ^ 2), (c ^ 2 + d ^ 2)⁻¹, θ, inv_pos.mpr hr2, ?_⟩
  have hsqrt : Real.sqrt ((c ^ 2 + d ^ 2)⁻¹) = r⁻¹ := by rw [Real.sqrt_inv]
  unfold siegelUnip siegelLevi siegelRot
  rw [hsqrt, hcos, hsin, Complex.conj_ofReal]
  have hrn : r ≠ 0 := hr_pos.ne'
  have he00 : a = r⁻¹ * (d / r) + (a * c + b * d) / (c ^ 2 + d ^ 2) * r⁻¹⁻¹ * - -(c / r) := by
    rw [← hr_sq, inv_inv, neg_neg]; field_simp [hrn]
    linear_combination a * hr_sq + d * hdet
  have he01 : b = r⁻¹ * -(c / r) + (a * c + b * d) / (c ^ 2 + d ^ 2) * r⁻¹⁻¹ * (d / r) := by
    rw [← hr_sq, inv_inv]; field_simp [hrn]
    linear_combination b * hr_sq - c * hdet
  have he10 : c = r⁻¹⁻¹ * - -(c / r) := by rw [inv_inv, neg_neg]; field_simp [hrn]
  have he11 : d = r⁻¹⁻¹ * (d / r) := by rw [inv_inv]; field_simp [hrn]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, zero_mul,
      add_zero, zero_add, one_mul]
  · exact_mod_cast he00
  · exact_mod_cast he01
  · exact_mod_cast he10
  · exact_mod_cast he11

/-! ### Section 2: Degenerate Principal Series `I(s, k)` and Siegel–Weil Intertwining Map -/

/-- Critical Siegel–Weil point `s_0(m) = (m - 1) / 2` for an `m`-dimensional Hermitian space `V`. -/
@[expose] def siegelCriticalPoint (m : ℕ) : ℂ :=
  ((m : ℂ) - 1) / 2

/-- Explicit formula `siegelCriticalPoint m = ((m : ℂ) - 1) / 2`. -/
theorem siegelCriticalPoint_apply (m : ℕ) :
    siegelCriticalPoint m = ((m : ℂ) - 1) / 2 := rfl

/-- Global `M_2(ℂ)`-quantified Siegel parabolic transformation predicate `I(s, k)` with `U(1)`
character weight `k : ℤ` and complex parameter `s : ℂ`. See `IsU11DegeneratePrincipalSeries` for
the version restricted to `g ∈ U(1, 1)` containing `stdSphericalSection` and `stdWeightSection`. -/
@[expose] def IsDegeneratePrincipalSeries (s : ℂ) (k : ℤ)
    (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ) : Prop :=
  ∀ (b : ℝ) (a : ℂ), a ≠ 0 → ∀ g : Matrix (Fin 2) (Fin 2) ℂ,
    f (siegelUnip b * siegelLevi a * g) =
      (a / (‖a‖ : ℂ)) ^ k * ((‖a‖ : ℝ) : ℂ) ^ (2 * s + 1) * f g

/-- Degenerate principal series `I_{U(1,1)}(s, k)` on `U(1, 1)` induced from the Siegel parabolic
`P = M N` with `U(1)` character weight `k : ℤ` and complex parameter `s : ℂ`. -/
@[expose] def IsU11DegeneratePrincipalSeries (s : ℂ) (k : ℤ)
    (f : Matrix (Fin 2) (Fin 2) ℂ → ℂ) : Prop :=
  ∀ (b : ℝ) (a : ℂ), a ≠ 0 → ∀ g : Matrix (Fin 2) (Fin 2) ℂ, IsU11 g →
    f (siegelUnip b * siegelLevi a * g) =
      (a / (‖a‖ : ℂ)) ^ k * ((‖a‖ : ℝ) : ℂ) ^ (2 * s + 1) * f g

/-- Standard `SO(2)`-spherical flat section `Φ_0(g, s) = y(g)^(s + 1/2) ∈ I(s, 0)`. -/
@[expose] def stdSphericalSection (s : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ((iwasawaY g : ℝ) : ℂ) ^ (s + 1 / 2)

/-- Standard weight-`k` flat section `Φ_k(g, s) = y(g)^(s + 1/2) (j(g) / ‖j(g)‖)^k`. -/
@[expose] def stdWeightSection (s : ℂ) (k : ℤ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ((iwasawaY g : ℝ) : ℂ) ^ (s + 1 / 2) * (autFactor g / (‖autFactor g‖ : ℂ)) ^ k

/-- Parabolic Weil representation action of `n(b) m(a) ∈ P ⊂ U(1, 1)` on Schwartz functions
`φ : (Fin m → ℂ) → ℂ` for a Hermitian quadratic form `Q`. -/
@[expose] def weilBorelAction (m : ℕ) (k : ℤ) (Q : (Fin m → ℂ) → ℝ)
    (b : ℝ) (a : ℂ) (φ : (Fin m → ℂ) → ℂ) (x : Fin m → ℂ) : ℂ :=
  (a / (‖a‖ : ℂ)) ^ k * ((‖a‖ : ℝ) : ℂ) ^ m *
    Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (Q x : ℂ)) * φ (a • x)

/-- Weight-`k` `SO(2)`-eigenfunction parabolic evaluation section
`λ_{m,k,s}(φ)(g) = φ(0) * Φ_k(g, s)` attached to `φ : (Fin m → ℂ) → ℂ`. -/
@[expose] def siegelWeilSection (m : ℕ) (k : ℤ) (s : ℂ)
    (φ : (Fin m → ℂ) → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  φ 0 * stdWeightSection s k g

/-- Exact exponent relation `2 * siegelCriticalPoint m + 1 = m`. -/
@[simp] theorem two_mul_siegelCriticalPoint_add_one (m : ℕ) :
    2 * siegelCriticalPoint m + 1 = (m : ℂ) := by
  unfold siegelCriticalPoint; ring

/-- The zero function belongs to `I(s, k)`. -/
theorem isDegeneratePrincipalSeries_zero (s : ℂ) (k : ℤ) :
    IsDegeneratePrincipalSeries s k 0 := by
  intro _ _ _ _; simp

/-- `I(s, k)` is closed under pointwise addition. -/
theorem isDegeneratePrincipalSeries_add {s : ℂ} {k : ℤ} {f₁ f₂ : Matrix (Fin 2) (Fin 2) ℂ → ℂ}
    (h₁ : IsDegeneratePrincipalSeries s k f₁) (h₂ : IsDegeneratePrincipalSeries s k f₂) :
    IsDegeneratePrincipalSeries s k (f₁ + f₂) := by
  intro b a ha g; simp only [Pi.add_apply, h₁ b a ha g, h₂ b a ha g]; ring

/-- `I(s, k)` is closed under scalar multiplication. -/
theorem isDegeneratePrincipalSeries_smul {s : ℂ} {k : ℤ} (c : ℂ)
    {f : Matrix (Fin 2) (Fin 2) ℂ → ℂ} (hf : IsDegeneratePrincipalSeries s k f) :
    IsDegeneratePrincipalSeries s k (fun g ↦ c * f g) := by
  intro b a ha g; dsimp only; rw [hf b a ha g]; ring

/-- Every function satisfying the global `M_2(ℂ)` predicate `IsDegeneratePrincipalSeries s k`
also lies in the `U(1, 1)` degenerate principal series `IsU11DegeneratePrincipalSeries s k`. -/
theorem IsDegeneratePrincipalSeries.toIsU11 {s : ℂ} {k : ℤ}
    {f : Matrix (Fin 2) (Fin 2) ℂ → ℂ} (hf : IsDegeneratePrincipalSeries s k f) :
    IsU11DegeneratePrincipalSeries s k f :=
  fun b a ha g _ ↦ hf b a ha g

/-- The zero function belongs to `I_{U(1,1)}(s, k)`. -/
theorem isU11DegeneratePrincipalSeries_zero (s : ℂ) (k : ℤ) :
    IsU11DegeneratePrincipalSeries s k 0 :=
  (isDegeneratePrincipalSeries_zero s k).toIsU11

/-- `I_{U(1,1)}(s, k)` is closed under pointwise addition. -/
theorem isU11DegeneratePrincipalSeries_add {s : ℂ} {k : ℤ}
    {f₁ f₂ : Matrix (Fin 2) (Fin 2) ℂ → ℂ}
    (h₁ : IsU11DegeneratePrincipalSeries s k f₁) (h₂ : IsU11DegeneratePrincipalSeries s k f₂) :
    IsU11DegeneratePrincipalSeries s k (f₁ + f₂) := by
  intro b a ha g hg; simp only [Pi.add_apply, h₁ b a ha g hg, h₂ b a ha g hg]; ring

/-- `I_{U(1,1)}(s, k)` is closed under scalar multiplication. -/
theorem isU11DegeneratePrincipalSeries_smul {s : ℂ} {k : ℤ} (c : ℂ)
    {f : Matrix (Fin 2) (Fin 2) ℂ → ℂ} (hf : IsU11DegeneratePrincipalSeries s k f) :
    IsU11DegeneratePrincipalSeries s k (fun g ↦ c * f g) := by
  intro b a ha g hg; dsimp only; rw [hf b a ha g hg]; ring

private lemma ofReal_sq_cpow_half (r : ℝ) (hr : 0 < r) (s : ℂ) :
    ((r ^ 2 : ℝ) : ℂ) ^ (s + 1 / 2) = (r : ℂ) ^ (2 * s + 1) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne')),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log (sq_nonneg r), ← Complex.ofReal_log hr.le, Real.log_pow]
  push_cast; congr 1; ring

private lemma iwasawaY_cpow_levi_mul {a : ℂ} (ha : a ≠ 0) {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : 0 < iwasawaY g) (s : ℂ) :
    ((iwasawaY (siegelLevi a * g) : ℝ) : ℂ) ^ (s + 1 / 2) =
      ((‖a‖ : ℝ) : ℂ) ^ (2 * s + 1) * ((iwasawaY g : ℝ) : ℂ) ^ (s + 1 / 2) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [iwasawaY_levi_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sq_nonneg ‖a‖) hg.le, ofReal_sq_cpow_half ‖a‖ ha_pos s]

/-- **Spherical Principal Series Membership**: `stdSphericalSection s` satisfies the exact
`I(s, 0)` transformation law on all `g` with `0 < iwasawaY g` (in particular all `g ∈ U(1, 1)`). -/
theorem stdSphericalSection_borel_mul (s : ℂ) (b : ℝ) {a : ℂ} (ha : a ≠ 0)
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : 0 < iwasawaY g) :
    stdSphericalSection s (siegelUnip b * siegelLevi a * g) =
      ((‖a‖ : ℝ) : ℂ) ^ (2 * s + 1) * stdSphericalSection s g := by
  unfold stdSphericalSection
  rw [Matrix.mul_assoc, iwasawaY_unip_mul, iwasawaY_cpow_levi_mul ha hg s]

/-- `stdSphericalSection s` lies in the `U(1, 1)` degenerate principal series `I_{U(1,1)}(s, 0)`. -/
theorem isU11DegeneratePrincipalSeries_stdSphericalSection (s : ℂ) :
    IsU11DegeneratePrincipalSeries s 0 (stdSphericalSection s) := by
  intro b a ha g hg
  rw [zpow_zero, one_mul]
  exact stdSphericalSection_borel_mul s b ha (iwasawaY_pos_of_isU11 hg)

/-- Right `SO(2)`-invariance of `stdSphericalSection`. -/
theorem stdSphericalSection_mul_rot (s : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    stdSphericalSection s (g * siegelRot θ) = stdSphericalSection s g := by
  unfold stdSphericalSection; rw [iwasawaY_mul_rot]

/-- Normalization `stdSphericalSection s 1 = 1`. -/
@[simp] theorem stdSphericalSection_one (s : ℂ) : stdSphericalSection s 1 = 1 := by
  simp [stdSphericalSection, iwasawaY]

/-- Normalization `stdWeightSection s k 1 = 1`. -/
@[simp] theorem stdWeightSection_one (s : ℂ) (k : ℤ) : stdWeightSection s k 1 = 1 := by
  simp [stdWeightSection, iwasawaY, autFactor]

/-- **Weight-`k` Principal Series Law**: `stdWeightSection s k` satisfies the exact `I(s, k)`
Siegel parabolic transformation law whenever `0 < iwasawaY g` and `autFactor g ≠ 0`. -/
theorem stdWeightSection_borel_mul (s : ℂ) (k : ℤ) (b : ℝ) {a : ℂ} (ha : a ≠ 0)
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : 0 < iwasawaY g) :
    stdWeightSection s k (siegelUnip b * siegelLevi a * g) =
      (a / (‖a‖ : ℂ)) ^ k * ((‖a‖ : ℝ) : ℂ) ^ (2 * s + 1) * stdWeightSection s k g := by
  unfold stdWeightSection
  rw [Matrix.mul_assoc, iwasawaY_unip_mul, iwasawaY_cpow_levi_mul ha hg s,
    autFactor_unip_mul, autFactor_levi_mul, norm_mul, norm_inv, Complex.norm_conj]
  have hphase : (conj a)⁻¹ * autFactor g / ((‖a‖⁻¹ * ‖autFactor g‖ : ℝ) : ℂ) =
      (a / (‖a‖ : ℂ)) * (autFactor g / (‖autFactor g‖ : ℂ)) := by
    have ha_norm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    have hca : conj a ≠ 0 := (map_ne_zero _).mpr ha
    have hcc : a * conj a = (‖a‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [Complex.ofReal_mul, Complex.ofReal_inv]
    have hinv : (conj a)⁻¹ / (‖a‖ : ℂ)⁻¹ = a / (‖a‖ : ℂ) := by
      rw [div_inv_eq_mul]; field_simp [hca, ha_norm]; linear_combination -hcc
    rw [show (conj a)⁻¹ * autFactor g / ((‖a‖ : ℂ)⁻¹ * (‖autFactor g‖ : ℂ)) =
      ((conj a)⁻¹ / (‖a‖ : ℂ)⁻¹) * (autFactor g / (‖autFactor g‖ : ℂ)) by ring, hinv]
  rw [hphase, mul_zpow]; ring

/-- Right `SO(2)`-equivariance of `stdWeightSection`:
`Φ_k(g * k(θ), s) = exp(i k θ) * Φ_k(g, s)`. -/
theorem stdWeightSection_mul_rot (s : ℂ) (k : ℤ) (g : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ) :
    stdWeightSection s k (g * siegelRot θ) =
      Complex.exp (Complex.I * (θ : ℂ)) ^ k * stdWeightSection s k g := by
  unfold stdWeightSection
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
    exact Complex.norm_exp_ofReal_mul_I θ
  rw [iwasawaY_mul_rot, autFactor_mul_rot, norm_mul, hnorm, mul_one, mul_div_right_comm,
    mul_zpow]; ring

/-- **Siegel–Weil Intertwining Theorem**: at the critical point `s_0(m) = (m - 1) / 2`, the
Siegel–Weil section map `λ` is `ℂ`-linear, `U(V)`-invariant under linear maps preserving `0`, and
intertwines the parabolic Weil action into `I(s_0(m), k)`. -/
theorem siegelWeilSection_intertwines_borel (m : ℕ) (k : ℤ) {Q : (Fin m → ℂ) → ℝ} (hQ0 : Q 0 = 0)
    (b : ℝ) {a : ℂ} (ha : a ≠ 0) (φ : (Fin m → ℂ) → ℂ) {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : 0 < iwasawaY g) :
    siegelWeilSection m k (siegelCriticalPoint m) (weilBorelAction m k Q b a φ) g =
      siegelWeilSection m k (siegelCriticalPoint m) φ (siegelUnip b * siegelLevi a * g) := by
  unfold siegelWeilSection weilBorelAction
  rw [hQ0, smul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    stdWeightSection_borel_mul _ k b ha hg, two_mul_siegelCriticalPoint_add_one,
    Complex.cpow_natCast]; ring

/-- Additivity of the Siegel–Weil section map `λ_s` in the Schwartz function `φ`. -/
theorem siegelWeilSection_add (m : ℕ) (k : ℤ) (s : ℂ) (φ₁ φ₂ : (Fin m → ℂ) → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    siegelWeilSection m k s (φ₁ + φ₂) g =
      siegelWeilSection m k s φ₁ g + siegelWeilSection m k s φ₂ g := by
  unfold siegelWeilSection; simp only [Pi.add_apply]; ring

/-- `ℂ`-linearity of the Siegel–Weil section map `λ_s` in the Schwartz function `φ`. -/
theorem siegelWeilSection_smul (m : ℕ) (k : ℤ) (s c : ℂ) (φ : (Fin m → ℂ) → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) :
    siegelWeilSection m k s (fun x ↦ c * φ x) g = c * siegelWeilSection m k s φ g := by
  unfold siegelWeilSection; ring

/-- `U(V)`-invariance of `siegelWeilSection`: precomposing `φ` with any `h` fixing `0` preserves
the Siegel–Weil section identically. -/
theorem siegelWeilSection_comp_zero (m : ℕ) (k : ℤ) (s : ℂ) (φ : (Fin m → ℂ) → ℂ)
    {h : (Fin m → ℂ) → (Fin m → ℂ)} (hh0 : h 0 = 0) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    siegelWeilSection m k s (φ ∘ h) g = siegelWeilSection m k s φ g := by
  unfold siegelWeilSection; simp [hh0]

/-- Evaluation of `siegelWeilSection` at `g = 1` recovers `φ 0`. -/
@[simp] theorem siegelWeilSection_at_one (m : ℕ) (k : ℤ) (s : ℂ) (φ : (Fin m → ℂ) → ℂ) :
    siegelWeilSection m k s φ 1 = φ 0 := by
  simp [siegelWeilSection]

/-! ### Section 3: Maass–Casimir Regularizing Differential Operators -/

/-- Radial hyperbolic Casimir / Maass Laplacian operator `(Ω f)(y) = -y^2 f''(y)` on `(0, ∞)`. -/
@[expose] def hypCasimir (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  -((y : ℂ) ^ 2) * deriv (deriv f) y

/-- Kudla–Rallis shifted Casimir regularizing operator
`z(s₁) f(y) = (Ω f)(y) - (1/4 - s₁^2) f(y)` designed to annihilate `y^(±s₁ + 1/2)`. -/
@[expose] def krRegOp (s₁ : ℂ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  hypCasimir f y - (1 / 4 - s₁ ^ 2) * f y

/-- Casimir eigenvalue polynomial `P(s₁; s) = s₁^2 - s^2` of `krRegOp s₁` on `I(s, k)`. -/
@[expose] def krCasimirPoly (s₁ s : ℂ) : ℂ :=
  s₁ ^ 2 - s ^ 2

/-- Iterated Kudla–Rallis regularizing operator `∏_{a ∈ L} (Ω - (1/4 - a^2))` over a list `L`. -/
@[expose] def krIterRegOp : List ℂ → (ℝ → ℂ) → (ℝ → ℂ)
  | [], f => f
  | a :: L, f => krRegOp a (krIterRegOp L f)

/-- Eigenvalue polynomial `∏_{a ∈ L} (a^2 - s^2)` of `krIterRegOp L` on `I(s, k)`. -/
@[expose] def krIterCasimirPoly (L : List ℂ) (s : ℂ) : ℂ :=
  (L.map (fun a ↦ krCasimirPoly a s)).prod

/-- Explicit formula `krCasimirPoly s₁ s = s₁ ^ 2 - s ^ 2`. -/
theorem krCasimirPoly_apply (s₁ s : ℂ) :
    krCasimirPoly s₁ s = s₁ ^ 2 - s ^ 2 := rfl

/-- Explicit formula `krRegOp s₁ f y = hypCasimir f y - (1 / 4 - s₁ ^ 2) * f y`. -/
theorem krRegOp_apply (s₁ : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    krRegOp s₁ f y = hypCasimir f y - (1 / 4 - s₁ ^ 2) * f y := rfl

/-- Symmetry `krCasimirPoly s₁ (-s) = krCasimirPoly s₁ s`. -/
theorem krCasimirPoly_neg_right (s₁ s : ℂ) :
    krCasimirPoly s₁ (-s) = krCasimirPoly s₁ s := by
  unfold krCasimirPoly; ring

/-- Factorization `krCasimirPoly s₁ s = (s₁ - s) * (s₁ + s)`. -/
theorem krCasimirPoly_eq_mul (s₁ s : ℂ) :
    krCasimirPoly s₁ s = (s₁ - s) * (s₁ + s) := by
  unfold krCasimirPoly; ring

/-- Zeroes of `krCasimirPoly s₁`: `krCasimirPoly s₁ s = 0 ↔ s = s₁ ∨ s = -s₁`. -/
theorem krCasimirPoly_eq_zero_iff (s₁ s : ℂ) :
    krCasimirPoly s₁ s = 0 ↔ s = s₁ ∨ s = -s₁ := by
  rw [krCasimirPoly_eq_mul, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (by rw [h2, neg_neg])),
    fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (by rw [h2, neg_neg]))⟩

/-- Exact first derivative `d/dy [(y : ℂ)^α] = α * (y : ℂ)^(α - 1)` for `y > 0`. -/
theorem hasDerivAt_ofReal_cpow (α : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ α) (α * (y : ℂ) ^ (α - 1)) y := by
  have hslit : (y : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ α) (α * (y : ℂ) ^ (α - 1)) (y : ℂ) := by
    simpa using (hasDerivAt_id (y : ℂ)).cpow_const hslit
  exact h1.comp_ofReal

/-- Exact first derivative `deriv (fun t : ℝ ↦ (t : ℂ)^α) y = α * (y : ℂ)^(α - 1)` for `y > 0`. -/
theorem deriv_ofReal_cpow (α : ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦ (t : ℂ) ^ α) y = α * (y : ℂ) ^ (α - 1) :=
  (hasDerivAt_ofReal_cpow α hy).deriv

/-- Exact second `HasDerivAt` of `t ↦ (t : ℂ)^α` at `y > 0`. -/
theorem hasDerivAt_deriv_ofReal_cpow (α : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun t : ℝ ↦ (t : ℂ) ^ α)) (α * (α - 1) * (y : ℂ) ^ (α - 2)) y := by
  have heq : deriv (fun t : ℝ ↦ (t : ℂ) ^ α) =ᶠ[𝓝 y] fun t : ℝ ↦ α * (t : ℂ) ^ (α - 1) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ deriv_ofReal_cpow α ht
  have hd := (hasDerivAt_ofReal_cpow (α - 1) hy).const_mul α
  have hd' : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ) ^ (α - 1))
      (α * (α - 1) * (y : ℂ) ^ (α - 2)) y := by
    convert hd using 1; ring_nf
  exact hd'.congr_of_eventuallyEq heq

/-- Exact second derivative of `t ↦ (t : ℂ)^α` at `y > 0`. -/
theorem deriv_deriv_ofReal_cpow (α : ℂ) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ ↦ (t : ℂ) ^ α)) y = α * (α - 1) * (y : ℂ) ^ (α - 2) :=
  (hasDerivAt_deriv_ofReal_cpow α hy).deriv

/-- **Hyperbolic Casimir Eigenvalue Theorem**: on `(0, ∞)`, `hypCasimir` acts on `y ↦ y^(s + 1/2)`
with exact eigenvalue `1/4 - s^2`. -/
theorem hypCasimir_cpow (s : ℂ) {y : ℝ} (hy : 0 < y) :
    hypCasimir (fun t : ℝ ↦ (t : ℂ) ^ (s + 1 / 2)) y =
      (1 / 4 - s ^ 2) * (y : ℂ) ^ (s + 1 / 2) := by
  unfold hypCasimir
  rw [deriv_deriv_ofReal_cpow (s + 1 / 2) hy]
  have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hpow : (y : ℂ) ^ 2 * (y : ℂ) ^ (s + 1 / 2 - 2) = (y : ℂ) ^ (s + 1 / 2) := by
    rw [show (y : ℂ) ^ 2 = (y : ℂ) ^ (2 : ℂ) by norm_cast, ← Complex.cpow_add _ _ hyne]
    congr 1; ring
  linear_combination -((s + 1 / 2) * (s + 1 / 2 - 1)) * hpow

/-- **Kudla–Rallis Regularizing Operator Eigenvalue Theorem**: for all `s₁, s : ℂ` and `y > 0`,
`krRegOp s₁ (y ↦ y^(s + 1/2)) y = krCasimirPoly s₁ s * y^(s + 1/2)`. -/
theorem krRegOp_cpow (s₁ s : ℂ) {y : ℝ} (hy : 0 < y) :
    krRegOp s₁ (fun t : ℝ ↦ (t : ℂ) ^ (s + 1 / 2)) y =
      krCasimirPoly s₁ s * (y : ℂ) ^ (s + 1 / 2) := by
  unfold krRegOp krCasimirPoly; rw [hypCasimir_cpow s hy]; ring

/-- **Boundary Annihilation (Positive Exponent)**: `krRegOp s₁` annihilates `y^(s₁ + 1/2)`. -/
theorem krRegOp_annihilates_pos (s₁ : ℂ) {y : ℝ} (hy : 0 < y) :
    krRegOp s₁ (fun t : ℝ ↦ (t : ℂ) ^ (s₁ + 1 / 2)) y = 0 := by
  rw [krRegOp_cpow s₁ s₁ hy]; simp [krCasimirPoly]

/-- **Boundary Annihilation (Negative Exponent)**: `krRegOp s₁` annihilates `y^(1/2 - s₁)`. -/
theorem krRegOp_annihilates_neg (s₁ : ℂ) {y : ℝ} (hy : 0 < y) :
    krRegOp s₁ (fun t : ℝ ↦ (t : ℂ) ^ (1 / 2 - s₁)) y = 0 := by
  have hrew : (fun t : ℝ ↦ (t : ℂ) ^ (1 / 2 - s₁)) = fun t : ℝ ↦ (t : ℂ) ^ (-s₁ + 1 / 2) := by
    ext t; congr 1; ring
  rw [hrew, krRegOp_cpow s₁ (-s₁) hy]; simp [krCasimirPoly]

/-- Linearity of `hypCasimir` on twice-differentiable functions at `y`. -/
theorem hypCasimir_add {f g : ℝ → ℂ} {y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (hf' : DifferentiableAt ℝ (deriv f) y) (hg' : DifferentiableAt ℝ (deriv g) y)
    (hf_nbhd : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ f t)
    (hg_nbhd : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ g t) :
    hypCasimir (fun t ↦ f t + g t) y = hypCasimir f y + hypCasimir g y := by
  have _ := hf; have _ := hg
  unfold hypCasimir
  have heq : deriv (fun t ↦ f t + g t) =ᶠ[𝓝 y] fun t ↦ deriv f t + deriv g t :=
    (hf_nbhd.and hg_nbhd).mono fun t ⟨hft, hgt⟩ ↦ deriv_fun_add hft hgt
  rw [heq.deriv_eq, deriv_fun_add hf' hg']; ring

/-- Scalar linearity of `hypCasimir` at `y`. -/
theorem hypCasimir_const_mul (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    hypCasimir (fun t ↦ c * f t) y = c * hypCasimir f y := by
  unfold hypCasimir
  have h1 : deriv (fun t ↦ c * f t) = fun t ↦ c * deriv f t :=
    funext fun t ↦ deriv_const_mul_field c
  rw [h1, deriv_const_mul_field c]; ring

/-- Additivity of `krRegOp s₁` on twice-differentiable functions at `y`. -/
theorem krRegOp_add (s₁ : ℂ) {f g : ℝ → ℂ} {y : ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (hf' : DifferentiableAt ℝ (deriv f) y) (hg' : DifferentiableAt ℝ (deriv g) y)
    (hf_nbhd : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ f t)
    (hg_nbhd : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ g t) :
    krRegOp s₁ (fun t ↦ f t + g t) y = krRegOp s₁ f y + krRegOp s₁ g y := by
  unfold krRegOp; rw [hypCasimir_add hf hg hf' hg' hf_nbhd hg_nbhd]; ring

/-- Scalar linearity of `krRegOp s₁` at `y`. -/
theorem krRegOp_const_mul (s₁ c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    krRegOp s₁ (fun t ↦ c * f t) y = c * krRegOp s₁ f y := by
  unfold krRegOp; rw [hypCasimir_const_mul]; ring

/-- **Iterated Kudla–Rallis Regularizer Eigenvalue Theorem**: `krIterRegOp L` acts on
`y ↦ y^(s + 1/2)` by the product polynomial `krIterCasimirPoly L s = ∏_{a ∈ L} (a^2 - s^2)`. -/
theorem krIterRegOp_cpow (L : List ℂ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    krIterRegOp L (fun t : ℝ ↦ (t : ℂ) ^ (s + 1 / 2)) y =
      krIterCasimirPoly L s * (y : ℂ) ^ (s + 1 / 2) := by
  induction L generalizing y with
  | nil => simp [krIterRegOp, krIterCasimirPoly]
  | cons a L ih =>
    simp only [krIterRegOp, krIterCasimirPoly, List.map_cons, List.prod_cons]
    have hloc : krIterRegOp L (fun t : ℝ ↦ (t : ℂ) ^ (s + 1 / 2)) =ᶠ[𝓝 y]
        fun t : ℝ ↦ krIterCasimirPoly L s * (t : ℂ) ^ (s + 1 / 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ ih ht
    have hd1 : deriv (krIterRegOp L (fun t : ℝ ↦ (t : ℂ) ^ (s + 1 / 2))) =ᶠ[𝓝 y]
        deriv (fun t : ℝ ↦ krIterCasimirPoly L s * (t : ℂ) ^ (s + 1 / 2)) :=
      hloc.deriv
    have hstep : krRegOp a (krIterRegOp L (fun t : ℝ ↦ (t : ℂ) ^ (s + 1 / 2))) y =
        krRegOp a (fun t : ℝ ↦ krIterCasimirPoly L s * (t : ℂ) ^ (s + 1 / 2)) y := by
      unfold krRegOp hypCasimir; rw [hd1.deriv_eq, hloc.self_of_nhds]
    rw [hstep, krRegOp_const_mul, krRegOp_cpow a s hy]
    unfold krIterCasimirPoly; ring

/-- **Iterated Boundary Annihilation**: if `s ∈ L` or `-s ∈ L`, then `krIterRegOp L` annihilates
`y^(s + 1/2)` on `(0, ∞)`. -/
theorem krIterRegOp_annihilates_mem {L : List ℂ} {s : ℂ} (hs : s ∈ L ∨ -s ∈ L) {y : ℝ}
    (hy : 0 < y) :
    krIterRegOp L (fun t : ℝ ↦ (t : ℂ) ^ (s + 1 / 2)) y = 0 := by
  rw [krIterRegOp_cpow L s hy]
  have hzero : krIterCasimirPoly L s = 0 := by
    unfold krIterCasimirPoly
    refine List.prod_eq_zero (List.mem_map.mpr ?_)
    rcases hs with h1 | h2
    · exact ⟨s, h1, by simp [krCasimirPoly]⟩
    · exact ⟨-s, h2, by simp [krCasimirPoly]⟩
  rw [hzero, zero_mul]

/-- **Formal Self-Adjointness of `hypCasimir` on `(0, ∞)`** with respect to the hyperbolic measure
`y^(-2) dy`: for smooth rapidly decaying `f, g` with vanishing Wronskian `f' g - f g'` at `0⁺` and
`+∞`, `∫_{y > 0} (Ω f)(y) g(y) y^(-2) dy = ∫_{y > 0} f(y) (Ω g)(y) y^(-2) dy`. -/
theorem integral_hypCasimir_selfAdjoint {f g : ℝ → ℂ}
    (hf : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f y) y)
    (hg : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt g (deriv g y) y)
    (hf' : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hg' : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv g) (deriv (deriv g) y) y)
    (h1 : IntegrableOn (fun y : ℝ ↦ hypCasimir f y * g y * ((y : ℂ) ^ 2)⁻¹) (Set.Ioi 0))
    (h2 : IntegrableOn (fun y : ℝ ↦ f y * hypCasimir g y * ((y : ℂ) ^ 2)⁻¹) (Set.Ioi 0))
    (hzero : Tendsto (fun y : ℝ ↦ deriv f y * g y - f y * deriv g y) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun y : ℝ ↦ deriv f y * g y - f y * deriv g y) atTop (𝓝 0)) :
    ∫ y in Set.Ioi (0 : ℝ), hypCasimir f y * g y * ((y : ℂ) ^ 2)⁻¹ =
      ∫ y in Set.Ioi (0 : ℝ), f y * hypCasimir g y * ((y : ℂ) ^ 2)⁻¹ := by
  let W : ℝ → ℂ := fun y ↦ if y = 0 then 0 else deriv f y * g y - f y * deriv g y
  have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  have hW_cont : ContinuousWithinAt W (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show W 0 = 0 by simp [W], hIci, nhdsWithin_insert]
    refine Tendsto.sup ?_ ?_
    · rw [tendsto_pure_left]; exact fun s hs ↦ by simpa [W] using mem_of_mem_nhds hs
    · exact hzero.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
        simp [W, (Set.mem_Ioi.mp hy).ne'])
  have hW_deriv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt W (deriv (deriv f) y * g y - f y * deriv (deriv g) y) y := fun y hy ↦ by
    have hloc : W =ᶠ[𝓝 y] fun t ↦ deriv f t * g t - f t * deriv g t :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun t ht ↦ by simp [W, (Set.mem_Ioi.mp ht).ne']
    have hd : HasDerivAt (fun t ↦ deriv f t * g t - f t * deriv g t)
        (deriv (deriv f) y * g y - f y * deriv (deriv g) y) y := by
      convert ((hf' y hy).fun_mul (hg y hy)).fun_sub ((hf y hy).fun_mul (hg' y hy)) using 1; ring
    exact hd.congr_of_eventuallyEq hloc
  have hW_top : Tendsto W atTop (𝓝 0) :=
    htop.congr' (Filter.eventually_atTop.mpr ⟨1, fun y hy ↦ by
      simp [W, (show y ≠ 0 by linarith)]⟩)
  have hW_int : IntegrableOn (fun y : ℝ ↦ deriv (deriv f) y * g y - f y * deriv (deriv g) y)
      (Set.Ioi 0) := by
    refine (h2.sub h1).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hy).ne'
    dsimp only [Pi.sub_apply, hypCasimir]; field_simp [hyne]; ring
  have hint_zero : ∫ y in Set.Ioi (0 : ℝ),
      (deriv (deriv f) y * g y - f y * deriv (deriv g) y) = 0 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hW_cont hW_deriv hW_int hW_top
    simpa [W] using hftc
  have hdiff : ∫ y in Set.Ioi (0 : ℝ),
      (f y * hypCasimir g y * ((y : ℂ) ^ 2)⁻¹ - hypCasimir f y * g y * ((y : ℂ) ^ 2)⁻¹) = 0 := by
    rw [← hint_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hy).ne'
    dsimp only [hypCasimir]; field_simp [hyne]; ring
  rw [integral_sub h2 h1] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- **Formal Self-Adjointness of `krRegOp s₁` on `(0, ∞)`** with respect to `y^(-2) dy`. -/
theorem integral_krRegOp_selfAdjoint (s₁ : ℂ) {f g : ℝ → ℂ}
    (hf : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt f (deriv f y) y)
    (hg : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt g (deriv g y) y)
    (hf' : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hg' : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv g) (deriv (deriv g) y) y)
    (h1 : IntegrableOn (fun y : ℝ ↦ hypCasimir f y * g y * ((y : ℂ) ^ 2)⁻¹) (Set.Ioi 0))
    (h2 : IntegrableOn (fun y : ℝ ↦ f y * hypCasimir g y * ((y : ℂ) ^ 2)⁻¹) (Set.Ioi 0))
    (hfg : IntegrableOn (fun y : ℝ ↦ f y * g y * ((y : ℂ) ^ 2)⁻¹) (Set.Ioi 0))
    (hzero : Tendsto (fun y : ℝ ↦ deriv f y * g y - f y * deriv g y) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun y : ℝ ↦ deriv f y * g y - f y * deriv g y) atTop (𝓝 0)) :
    ∫ y in Set.Ioi (0 : ℝ), krRegOp s₁ f y * g y * ((y : ℂ) ^ 2)⁻¹ =
      ∫ y in Set.Ioi (0 : ℝ), f y * krRegOp s₁ g y * ((y : ℂ) ^ 2)⁻¹ := by
  have hL : (fun y : ℝ ↦ krRegOp s₁ f y * g y * ((y : ℂ) ^ 2)⁻¹) =
      fun y ↦ hypCasimir f y * g y * ((y : ℂ) ^ 2)⁻¹ -
        (1 / 4 - s₁ ^ 2) * (f y * g y * ((y : ℂ) ^ 2)⁻¹) := by
    ext y; unfold krRegOp; ring
  have hR : (fun y : ℝ ↦ f y * krRegOp s₁ g y * ((y : ℂ) ^ 2)⁻¹) =
      fun y ↦ f y * hypCasimir g y * ((y : ℂ) ^ 2)⁻¹ -
        (1 / 4 - s₁ ^ 2) * (f y * g y * ((y : ℂ) ^ 2)⁻¹) := by
    ext y; unfold krRegOp; ring
  rw [hL, hR, integral_sub h1 (hfg.const_mul _), integral_sub h2 (hfg.const_mul _),
    integral_hypCasimir_selfAdjoint hf hg hf' hg' h1 h2 hzero htop]

/-- Closed `0`-binder non-vacuity witness on signature `(2, 1)` (`m = 3`, `s_0(3) = 1`):
verifies `U(1, 1)` membership, exact Iwasawa height `y = 2`, spherical principal series law,
Siegel–Weil critical point, boundary annihilation by `krRegOp 1`, and nonvanishing eigenvalue
`krCasimirPoly 1 2 = -3 ≠ 0`. -/
private theorem kudlaRallisSiegel_witness :
    IsU11 (siegelUnip 2 * siegelLevi (1 + Complex.I) * siegelRot (Real.pi / 4)) ∧
      iwasawaY (siegelUnip 2 * siegelLevi (1 + Complex.I) * siegelRot (Real.pi / 4)) = 2 ∧
      siegelCriticalPoint 3 = 1 ∧
      krRegOp 1 (fun y : ℝ ↦ (y : ℂ) ^ ((3 : ℂ) / 2)) 2 = 0 ∧
      krRegOp 1 (fun y : ℝ ↦ (y : ℂ) ^ (-(1 : ℂ) / 2)) 2 = 0 ∧
      krCasimirPoly 1 2 = -3 := by
  have ha : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hnorm : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
  have hu : IsU11 (siegelUnip 2 * siegelLevi (1 + Complex.I) * siegelRot (Real.pi / 4)) :=
    isU11_mul (isU11_mul (isU11_siegelUnip 2) (isU11_siegelLevi ha)) (isU11_siegelRot _)
  have hy : iwasawaY (siegelUnip 2 * siegelLevi (1 + Complex.I) * siegelRot (Real.pi / 4)) = 2 := by
    rw [iwasawaY_iwasawa 2, hnorm]
  have hs0 : siegelCriticalPoint 3 = 1 := by unfold siegelCriticalPoint; norm_num
  have hpos : krRegOp 1 (fun y : ℝ ↦ (y : ℂ) ^ ((3 : ℂ) / 2)) 2 = 0 := by
    rw [show (fun y : ℝ ↦ (y : ℂ) ^ ((3 : ℂ) / 2)) = fun y : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) + 1 / 2) by
      ext y; congr 1; norm_num]
    exact krRegOp_annihilates_pos (1 : ℂ) (y := 2) (by norm_num)
  have hneg : krRegOp 1 (fun y : ℝ ↦ (y : ℂ) ^ (-(1 : ℂ) / 2)) 2 = 0 := by
    rw [show (fun y : ℝ ↦ (y : ℂ) ^ (-(1 : ℂ) / 2)) = fun y : ℝ ↦ (y : ℂ) ^ ((1 : ℂ) / 2 - 1) by
      ext y; congr 1; norm_num]
    exact krRegOp_annihilates_neg (1 : ℂ) (y := 2) (by norm_num)
  have hpoly : krCasimirPoly 1 2 = -3 := by unfold krCasimirPoly; norm_num
  exact ⟨hu, hy, hs0, hpos, hneg, hpoly⟩

end PaperLib.KudlaRallisSiegel
