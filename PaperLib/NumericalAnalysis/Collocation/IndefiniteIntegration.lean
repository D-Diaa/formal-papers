/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Weighted Lagrange Indefinite Integration Matrices and Stenger's Eigenvalue Conjecture

Develops the collocation theory of weighted Lagrange forward and backward indefinite integration
matrices on bounded real intervals, establishes their exact algebraic, scaling, and reflection
isospectrality identities, formulates Stenger's open spectral positivity conjecture for orthogonal
polynomial zeros, and proves unconditional spectral positivity in ranks `n = 1` and `n = 2` for
arbitrary positive weights.

## Main declarations

* **Definitions**: `Collocation.quadWeight`, `Collocation.indefIntMatrixPos`,
  `Collocation.indefIntMatrixNeg`, `Collocation.revPermMatrix`,
  `Collocation.HasPositiveRealSpectrum`, `Collocation.StengerEigenvalueConjectureFor`,
  `Collocation.StengerEigenvalueConjecture`.
* **Structural, scaling, and reflection identities**:
  `Collocation.indefIntMatrixPos_add_indefIntMatrixNeg`, `Collocation.indefIntMatrixPos_mulVec_one`,
  `Collocation.indefIntMatrixNeg_mulVec_one`, `Collocation.indefIntMatrixPos_affine`,
  `Collocation.indefIntMatrixNeg_affine`, `Collocation.indefIntMatrixPos_affine_const_one`,
  `Collocation.indefIntMatrixNeg_affine_const_one`, `Collocation.revPermMatrix_mul_revPermMatrix`,
  `Collocation.revPermMatrix_mul_indefIntMatrixPos_mul_revPermMatrix`,
  `Collocation.charpoly_indefIntMatrixNeg_eq`, `Collocation.spectrum_indefIntMatrixNeg_eq`.
* **Spectral positivity infrastructure and low-rank theorems**:
  `Collocation.hasPositiveRealSpectrum_iff_charpoly`,
  `Collocation.hasPositiveRealSpectrum_iff_forall_eigenvector`,
  `Collocation.isUnit_of_hasPositiveRealSpectrum`,
  `Collocation.hasPositiveRealSpectrum_fin_one_iff`,
  `Collocation.hasPositiveRealSpectrum_fin_two_of_trace_pos_of_det_pos`,
  `Collocation.hasPositiveRealSpectrum_fin_three_of_routhHurwitz`,
  `Collocation.hasPositiveRealSpectrum_indefIntMatrixPos_one`,
  `Collocation.hasPositiveRealSpectrum_indefIntMatrixNeg_one`,
  `Collocation.hasPositiveRealSpectrum_indefIntMatrixPos_two`,
  `Collocation.hasPositiveRealSpectrum_indefIntMatrixNeg_two`,
  `Collocation.stengerEigenvalueConjectureFor_one`,
  `Collocation.stengerEigenvalueConjectureFor_two`.
-/

@[expose] public section

open Finset MeasureTheory Matrix Polynomial
open scoped BigOperators

namespace Collocation

section Definitions

/-- The `k`-th nodal interpolatory quadrature weight on `[a, b]` associated with nodes
`x : Fin n → ℝ` and weight `w : ℝ → ℝ`: `∫ t in a..b, (Lagrange.basis univ x k).eval t * w t`. -/
noncomputable def quadWeight {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) (k : Fin n) : ℝ :=
  ∫ t in a..b, (Lagrange.basis Finset.univ x k).eval t * w t

theorem quadWeight_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) (k : Fin n) :
    quadWeight a b x w k = ∫ t in a..b, (Lagrange.basis Finset.univ x k).eval t * w t :=
  rfl

/-- Weighted Lagrange forward indefinite integration matrix `A⁺(a; x, w)` with `(j, k)` entry
`∫ t in a..(x j), (Lagrange.basis Finset.univ x k).eval t * w t`. -/
noncomputable def indefIntMatrixPos {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ t in a..(x j), (Lagrange.basis Finset.univ x k).eval t * w t

theorem indefIntMatrixPos_def {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) :
    indefIntMatrixPos a x w =
      Matrix.of fun j k ↦ ∫ t in a..(x j), (Lagrange.basis Finset.univ x k).eval t * w t :=
  rfl

@[simp, grind =]
theorem indefIntMatrixPos_apply {n : ℕ} (a : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) (j k : Fin n) :
    indefIntMatrixPos a x w j k =
      ∫ t in a..(x j), (Lagrange.basis Finset.univ x k).eval t * w t :=
  rfl

/-- Weighted Lagrange backward indefinite integration matrix `A⁻(b; x, w)` with `(j, k)` entry
`∫ t in (x j)..b, (Lagrange.basis Finset.univ x k).eval t * w t`. -/
noncomputable def indefIntMatrixNeg {n : ℕ} (b : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∫ t in (x j)..b, (Lagrange.basis Finset.univ x k).eval t * w t

theorem indefIntMatrixNeg_def {n : ℕ} (b : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) :
    indefIntMatrixNeg b x w =
      Matrix.of fun j k ↦ ∫ t in (x j)..b, (Lagrange.basis Finset.univ x k).eval t * w t :=
  rfl

@[simp, grind =]
theorem indefIntMatrixNeg_apply {n : ℕ} (b : ℝ) (x : Fin n → ℝ) (w : ℝ → ℝ) (j k : Fin n) :
    indefIntMatrixNeg b x w j k =
      ∫ t in (x j)..b, (Lagrange.basis Finset.univ x k).eval t * w t :=
  rfl

/-- The `n × n` order-reversing permutation matrix over `ℝ`, with `(j, k)` entry `1` if
`j = Fin.rev k` and `0` otherwise. -/
def revPermMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ if j = Fin.rev k then 1 else 0

theorem revPermMatrix_def (n : ℕ) :
    revPermMatrix n = Matrix.of fun j k ↦ if j = Fin.rev k then 1 else 0 :=
  rfl

@[simp, grind =]
theorem revPermMatrix_apply (n : ℕ) (j k : Fin n) :
    revPermMatrix n j k = if j = Fin.rev k then 1 else 0 :=
  rfl

end Definitions

section StructuralIdentities

private lemma basis_mul_weight_intervalIntegrable {n : ℕ} {a b c d : ℝ} {x : Fin n → ℝ}
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b) (hc : c ∈ Set.uIcc a b)
    (hd : d ∈ Set.uIcc a b) (k : Fin n) :
    IntervalIntegrable (fun t ↦ (Lagrange.basis Finset.univ x k).eval t * w t) volume c d := by
  have hwcd : IntervalIntegrable w volume c d := hw.mono_set (Set.uIcc_subset_uIcc hc hd)
  exact hwcd.continuousOn_mul (Lagrange.basis Finset.univ x k).continuous.continuousOn

/-- **Rank-one sum decomposition**: when `w` is interval integrable on `[a, b]` and every node
`x j` belongs to `Set.uIcc a b`, the sum of the forward and backward integration matrices has
constant columns equal to `quadWeight a b x w`. -/
theorem indefIntMatrixPos_add_indefIntMatrixNeg {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume a b) (hx : ∀ j, x j ∈ Set.uIcc a b) (j k : Fin n) :
    (indefIntMatrixPos a x w + indefIntMatrixNeg b x w) j k = quadWeight a b x w k := by
  simp only [Matrix.add_apply, indefIntMatrixPos_apply, indefIntMatrixNeg_apply, quadWeight_def]
  have h1 : IntervalIntegrable (fun t ↦ (Lagrange.basis Finset.univ x k).eval t * w t) volume
      a (x j) :=
    basis_mul_weight_intervalIntegrable hw Set.left_mem_uIcc (hx j) k
  have h2 : IntervalIntegrable (fun t ↦ (Lagrange.basis Finset.univ x k).eval t * w t) volume
      (x j) b :=
    basis_mul_weight_intervalIntegrable hw (hx j) Set.right_mem_uIcc k
  exact intervalIntegral.integral_add_adjacent_intervals h1 h2

/-- **Forward row-sum identity**: if `1 ≤ n`, `x` is injective, and `w` is integrable on `a..(x j)`,
the `j`-th entry of `indefIntMatrixPos a x w *ᵥ 1` equals `∫ t in a..(x j), w t`. -/
theorem indefIntMatrixPos_mulVec_one {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {w : ℝ → ℝ} (j : Fin n)
    (hw : IntervalIntegrable w volume a (x j)) :
    (indefIntMatrixPos a x w *ᵥ (fun _ ↦ (1 : ℝ))) j = ∫ t in a..(x j), w t := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum : ∑ k : Fin n, Lagrange.basis Finset.univ x k = 1 :=
    Lagrange.sum_basis hx.injOn hne
  rw [Matrix.mulVec, dotProduct]
  simp only [mul_one, indefIntMatrixPos_apply]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hev := congrArg (Polynomial.eval t) hsum
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at hev
    rw [← Finset.sum_mul, hev, one_mul]
  · intro k _
    exact hw.continuousOn_mul (Lagrange.basis Finset.univ x k).continuous.continuousOn

/-- **Backward row-sum identity**: if `1 ≤ n`, `x` is injective, and `w` is integrable on
`(x j)..b`, the `j`-th entry of `indefIntMatrixNeg b x w *ᵥ 1` equals `∫ t in (x j)..b, w t`. -/
theorem indefIntMatrixNeg_mulVec_one {n : ℕ} (hn : 1 ≤ n) {b : ℝ} {x : Fin n → ℝ}
    (hx : Function.Injective x) {w : ℝ → ℝ} (j : Fin n)
    (hw : IntervalIntegrable w volume (x j) b) :
    (indefIntMatrixNeg b x w *ᵥ (fun _ ↦ (1 : ℝ))) j = ∫ t in (x j)..b, w t := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum : ∑ k : Fin n, Lagrange.basis Finset.univ x k = 1 :=
    Lagrange.sum_basis hx.injOn hne
  rw [Matrix.mulVec, dotProduct]
  simp only [mul_one, indefIntMatrixNeg_apply]
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hev := congrArg (Polynomial.eval t) hsum
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at hev
    rw [← Finset.sum_mul, hev, one_mul]
  · intro k _
    exact hw.continuousOn_mul (Lagrange.basis Finset.univ x k).continuous.continuousOn

/-- **Affine interval scaling for forward integration matrices**: under the affine bijection
`φ(u) = (a + b) / 2 + ((b - a) / 2) * u` from `[-1, 1]` onto `[a, b]` (`a < b`), the matrix
with pullback weight scales by `(b - a) / 2`. -/
theorem indefIntMatrixPos_affine {n : ℕ} {a b : ℝ} (hab : a < b) (x : Fin n → ℝ) (w : ℝ → ℝ) :
    indefIntMatrixPos a (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
        (fun y ↦ w ((2 * y - (a + b)) / (b - a))) =
      ((b - a) / 2) • indefIntMatrixPos (-1) x w := by
  set m : ℝ := (a + b) / 2
  set h : ℝ := (b - a) / 2
  have hh_ne : h ≠ 0 := by dsimp [h]; linarith
  have hba_ne : b - a ≠ 0 := by linarith
  ext j k
  simp only [indefIntMatrixPos_apply, Matrix.smul_apply, smul_eq_mul]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun y ↦ (Lagrange.basis Finset.univ (fun r ↦ m + h * x r) k).eval y *
      w ((2 * y - (a + b)) / (b - a))) h m (a := -1) (b := x j)
  have hma : m + h * (-1) = a := by dsimp [m, h]; ring
  rw [hma, smul_eq_mul] at hcomp
  rw [← hcomp]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hbas := Lagrange.eval_basis_affine (s := Finset.univ) (ξ := x) (t₀ := m) hh_ne k u
  have harg : (2 * (m + h * u) - (a + b)) / (b - a) = u := by
    dsimp [m, h]; field_simp [hba_ne]; ring
  rw [hbas, harg]

/-- **Affine interval scaling for backward integration matrices**. -/
theorem indefIntMatrixNeg_affine {n : ℕ} {a b : ℝ} (hab : a < b) (x : Fin n → ℝ) (w : ℝ → ℝ) :
    indefIntMatrixNeg b (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j)
        (fun y ↦ w ((2 * y - (a + b)) / (b - a))) =
      ((b - a) / 2) • indefIntMatrixNeg 1 x w := by
  set m : ℝ := (a + b) / 2
  set h : ℝ := (b - a) / 2
  have hh_ne : h ≠ 0 := by dsimp [h]; linarith
  have hba_ne : b - a ≠ 0 := by linarith
  ext j k
  simp only [indefIntMatrixNeg_apply, Matrix.smul_apply, smul_eq_mul]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun y ↦ (Lagrange.basis Finset.univ (fun r ↦ m + h * x r) k).eval y *
      w ((2 * y - (a + b)) / (b - a))) h m (a := x j) (b := 1)
  have hmb : m + h * 1 = b := by dsimp [m, h]; ring
  rw [hmb, smul_eq_mul] at hcomp
  rw [← hcomp]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hbas := Lagrange.eval_basis_affine (s := Finset.univ) (ξ := x) (t₀ := m) hh_ne k u
  have harg : (2 * (m + h * u) - (a + b)) / (b - a) = u := by
    dsimp [m, h]; field_simp [hba_ne]; ring
  rw [hbas, harg]

/-- Specialization of `indefIntMatrixPos_affine` to the unit weight `w ≡ 1`. -/
theorem indefIntMatrixPos_affine_const_one {n : ℕ} {a b : ℝ} (hab : a < b) (x : Fin n → ℝ) :
    indefIntMatrixPos a (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j) (fun _ ↦ 1) =
      ((b - a) / 2) • indefIntMatrixPos (-1) x (fun _ ↦ 1) :=
  indefIntMatrixPos_affine hab x (fun _ ↦ 1)

/-- Specialization of `indefIntMatrixNeg_affine` to the unit weight `w ≡ 1`. -/
theorem indefIntMatrixNeg_affine_const_one {n : ℕ} {a b : ℝ} (hab : a < b) (x : Fin n → ℝ) :
    indefIntMatrixNeg b (fun j ↦ (a + b) / 2 + ((b - a) / 2) * x j) (fun _ ↦ 1) =
      ((b - a) / 2) • indefIntMatrixNeg 1 x (fun _ ↦ 1) :=
  indefIntMatrixNeg_affine hab x (fun _ ↦ 1)

/-- `revPermMatrix n` is an involution: `revPermMatrix n * revPermMatrix n = 1`. -/
@[simp]
theorem revPermMatrix_mul_revPermMatrix (n : ℕ) :
    revPermMatrix n * revPermMatrix n = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp [revPermMatrix_apply]
  · intro m _ hm
    have hjm : j ≠ Fin.rev m := fun h ↦ hm (by simp [h])
    simp [revPermMatrix_apply, hjm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma eval_lagrangeBasis_rev_symm {n : ℕ} {c : ℝ} {x : Fin n → ℝ}
    (hx : ∀ m : Fin n, x (Fin.rev m) = c - x m) (k : Fin n) (t : ℝ) :
    (Lagrange.basis Finset.univ x (Fin.rev k)).eval t =
      (Lagrange.basis Finset.univ x k).eval (c - t) := by
  rw [Lagrange.basis, Lagrange.basis, Polynomial.eval_prod, Polynomial.eval_prod]
  refine Finset.prod_bij (fun m _ ↦ Fin.rev m) (fun m hm ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun m hm ↦ ⟨Fin.rev m, ?_, Fin.rev_rev m⟩) (fun m _ ↦ ?_)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
    intro h
    exact hm (by simpa [Fin.rev_rev] using congrArg Fin.rev h)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
    intro h
    exact hm (Fin.rev_injective (by simpa [Fin.rev_rev] using h))
  · simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, hx m, hx k]
    have hnum : t - x m = -((c - t) - (c - x m)) := by ring
    have hden : (c - x k) - x m = -(x k - (c - x m)) := by ring
    calc
      (c - x k - x m)⁻¹ * (t - x m)
        = (-(x k - (c - x m)))⁻¹ * -((c - t) - (c - x m)) := by rw [hnum, hden]
      _ = (x k - (c - x m))⁻¹ * (c - t - (c - x m)) := by rw [inv_neg, neg_mul_neg]

/-- **Reflection conjugation identity**: if `x (Fin.rev k) = a + b - x k` for all `k` and
`w (a + b - t) = w t` for all `t ∈ Set.uIcc (x j) b`, then conjugating `indefIntMatrixPos a x w`
by `revPermMatrix n` produces `indefIntMatrixNeg b x w`. -/
theorem revPermMatrix_mul_indefIntMatrixPos_mul_revPermMatrix {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    {w : ℝ → ℝ} (hx : ∀ k : Fin n, x (Fin.rev k) = a + b - x k)
    (hw : ∀ j : Fin n, Set.EqOn (fun t ↦ w (a + b - t)) w (Set.uIcc (x j) b)) :
    revPermMatrix n * indefIntMatrixPos a x w * revPermMatrix n = indefIntMatrixNeg b x w := by
  ext j k
  rw [Matrix.mul_apply]
  have hleft : ∀ m : Fin n,
      (revPermMatrix n * indefIntMatrixPos a x w) j m =
        indefIntMatrixPos a x w (Fin.rev j) m := by
    intro m
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev j)]
    · simp [revPermMatrix_apply]
    · intro r _ hr
      have hjr : j ≠ Fin.rev r := fun h ↦ hr (by simp [h])
      simp [revPermMatrix_apply, hjr]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hleft]
  rw [Finset.sum_eq_single (Fin.rev k)]
  · simp only [revPermMatrix_apply, ↓reduceIte, mul_one, indefIntMatrixPos_apply,
      indefIntMatrixNeg_apply]
    rw [hx j]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ (Lagrange.basis Finset.univ x (Fin.rev k)).eval t * w t) (a + b) (a := x j) (b := b)
    have hab1 : a + b - b = a := by ring
    rw [hab1] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hrev := eval_lagrangeBasis_rev_symm hx k (a + b - t)
    have hrev2 : (Lagrange.basis Finset.univ x (Fin.rev k)).eval (a + b - t) =
        (Lagrange.basis Finset.univ x k).eval t := by
      simpa only [sub_sub_cancel] using hrev
    have hw_t : w (a + b - t) = w t := hw j ht
    rw [hrev2, hw_t]
  · intro m _ hm
    have hzero : revPermMatrix n m k = 0 := by
      rw [revPermMatrix_apply, ite_eq_right_iff]
      intro h
      exact absurd h hm
    rw [hzero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ _) hk

/-- **Characteristic polynomial equality under reflection symmetry**. -/
theorem charpoly_indefIntMatrixNeg_eq {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {w : ℝ → ℝ}
    (hx : ∀ k : Fin n, x (Fin.rev k) = a + b - x k)
    (hw : ∀ j : Fin n, Set.EqOn (fun t ↦ w (a + b - t)) w (Set.uIcc (x j) b)) :
    (indefIntMatrixNeg b x w).charpoly = (indefIntMatrixPos a x w).charpoly := by
  rw [← revPermMatrix_mul_indefIntMatrixPos_mul_revPermMatrix hx hw]
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, revPermMatrix_mul_revPermMatrix,
    Matrix.one_mul]

/-- **Spectral equality under reflection symmetry**: `indefIntMatrixNeg b x w` and
`indefIntMatrixPos a x w` have identical complex spectra. -/
theorem spectrum_indefIntMatrixNeg_eq {n : ℕ} {a b : ℝ} {x : Fin n → ℝ} {w : ℝ → ℝ}
    (hx : ∀ k : Fin n, x (Fin.rev k) = a + b - x k)
    (hw : ∀ j : Fin n, Set.EqOn (fun t ↦ w (a + b - t)) w (Set.uIcc (x j) b)) :
    spectrum ℂ ((indefIntMatrixNeg b x w).map Complex.ofReal) =
      spectrum ℂ ((indefIntMatrixPos a x w).map Complex.ofReal) := by
  have hchar := charpoly_indefIntMatrixNeg_eq hx hw
  ext z
  have h1 : z ∈ spectrum ℂ ((indefIntMatrixNeg b x w).map Complex.ofReal) ↔
      ((indefIntMatrixNeg b x w).charpoly.map (algebraMap ℝ ℂ)).eval z = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
    change Polynomial.eval z (((indefIntMatrixNeg b x w).map (algebraMap ℝ ℂ)).charpoly) = 0 ↔ _
    rw [Matrix.charpoly_map]
  have h2 : z ∈ spectrum ℂ ((indefIntMatrixPos a x w).map Complex.ofReal) ↔
      ((indefIntMatrixPos a x w).charpoly.map (algebraMap ℝ ℂ)).eval z = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
    change Polynomial.eval z (((indefIntMatrixPos a x w).map (algebraMap ℝ ℂ)).charpoly) = 0 ↔ _
    rw [Matrix.charpoly_map]
  rw [h1, h2, hchar]

end StructuralIdentities

section Conjecture

/-- A square real matrix `M : Matrix (Fin n) (Fin n) ℝ` has **strictly positive real spectrum**
if every element `z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))` satisfies `0 < z.re`. -/
def HasPositiveRealSpectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), 0 < z.re

theorem hasPositiveRealSpectrum_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasPositiveRealSpectrum M =
      (∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), 0 < z.re) :=
  rfl

@[simp, grind =]
theorem hasPositiveRealSpectrum_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasPositiveRealSpectrum M ↔
      ∀ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), 0 < z.re :=
  Iff.rfl

/-- Characterization of `HasPositiveRealSpectrum` via roots of the characteristic polynomial. -/
theorem hasPositiveRealSpectrum_iff_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasPositiveRealSpectrum M ↔
      ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → 0 < z.re := by
  simp only [hasPositiveRealSpectrum_iff, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- Characterization of `HasPositiveRealSpectrum` via complex eigenvectors. -/
theorem hasPositiveRealSpectrum_iff_forall_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasPositiveRealSpectrum M ↔
      ∀ (z : ℂ) (v : Fin n → ℂ), v ≠ 0 → M.map Complex.ofReal *ᵥ v = z • v → 0 < z.re := by
  simp only [hasPositiveRealSpectrum_iff, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · intro h z v hv hmv
    exact h z ⟨v, hv, hmv⟩
  · rintro h z ⟨v, hv, hmv⟩
    exact h z v hv hmv

/-- Every matrix with strictly positive real spectrum is nonsingular (both over `ℂ` and `ℝ`). -/
theorem isUnit_of_hasPositiveRealSpectrum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : HasPositiveRealSpectrum M) :
    IsUnit (M.map (algebraMap ℝ ℂ)) ∧ IsUnit M := by
  have h0C : (0 : ℂ) ∉ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := fun h0 ↦ by
    have := hM 0 h0
    simp at this
  have hunitC : IsUnit (M.map (algebraMap ℝ ℂ)) :=
    (spectrum.zero_notMem_iff (R := ℂ) (a := M.map (algebraMap ℝ ℂ))).mp h0C
  have hdetC : (M.map (algebraMap ℝ ℂ)).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunitC |>.ne_zero
  have hdetR : M.det ≠ 0 := by
    intro h0
    apply hdetC
    have hmap : (M.map (algebraMap ℝ ℂ)).det = (algebraMap ℝ ℂ) M.det := by
      simpa using (RingHom.map_det (algebraMap ℝ ℂ) M).symm
    rw [hmap, h0, map_zero]
  exact ⟨hunitC, (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdetR)⟩

/-- **Stenger's Eigenvalue Conjecture at rank `n`**: for every bounded open interval `(a, b)`,
every weight `w : ℝ → ℝ` strictly positive almost everywhere on `(a, b)` with finite moments of all
orders, every monic orthogonal polynomial system `(P, h)` on `(a, b)` with respect to `w`, and
every strictly increasing enumeration `x : Fin n → ℝ` of `n` interior zeros of `P n` in `(a, b)`,
both `indefIntMatrixPos a x w` and `indefIntMatrixNeg b x w` have strictly positive real spectrum.

Reference: F. Stenger (2018), *Indefinite Integration Operators Identities and their
Approximations*; W. Gautschi and E. Hairer, *On conjectures of Stenger in the theory of
orthogonal polynomials*, J. Inequal. Appl. 2019, Paper No. 159. -/
def StengerEigenvalueConjectureFor (n : ℕ) : Prop :=
  ∀ (a b : ℝ), a < b →
    ∀ (w : ℝ → ℝ),
      (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t) →
      (∀ m : ℕ, IntegrableOn (fun t ↦ t ^ m * w t) (Set.Ioo a b) volume) →
      ∀ (P : ℕ → ℝ[X]) (h : ℕ → ℝ),
        Polynomial.IsMonicOrthogonalOn (Set.Ioo a b) w P h →
        ∀ (x : Fin n → ℝ),
          StrictMono x → (∀ j, x j ∈ Set.Ioo a b) → (∀ j, (P n).eval (x j) = 0) →
          HasPositiveRealSpectrum (indefIntMatrixPos a x w) ∧
            HasPositiveRealSpectrum (indefIntMatrixNeg b x w)

theorem stengerEigenvalueConjectureFor_def (n : ℕ) :
    StengerEigenvalueConjectureFor n =
      (∀ (a b : ℝ), a < b →
        ∀ (w : ℝ → ℝ),
          (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t) →
          (∀ m : ℕ, IntegrableOn (fun t ↦ t ^ m * w t) (Set.Ioo a b) volume) →
          ∀ (P : ℕ → ℝ[X]) (h : ℕ → ℝ),
            Polynomial.IsMonicOrthogonalOn (Set.Ioo a b) w P h →
            ∀ (x : Fin n → ℝ),
              StrictMono x → (∀ j, x j ∈ Set.Ioo a b) → (∀ j, (P n).eval (x j) = 0) →
              HasPositiveRealSpectrum (indefIntMatrixPos a x w) ∧
                HasPositiveRealSpectrum (indefIntMatrixNeg b x w)) :=
  rfl

@[simp]
theorem stengerEigenvalueConjectureFor_iff (n : ℕ) :
    StengerEigenvalueConjectureFor n ↔
      ∀ (a b : ℝ), a < b →
        ∀ (w : ℝ → ℝ),
          (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t) →
          (∀ m : ℕ, IntegrableOn (fun t ↦ t ^ m * w t) (Set.Ioo a b) volume) →
          ∀ (P : ℕ → ℝ[X]) (h : ℕ → ℝ),
            Polynomial.IsMonicOrthogonalOn (Set.Ioo a b) w P h →
            ∀ (x : Fin n → ℝ),
              StrictMono x → (∀ j, x j ∈ Set.Ioo a b) → (∀ j, (P n).eval (x j) = 0) →
              HasPositiveRealSpectrum (indefIntMatrixPos a x w) ∧
                HasPositiveRealSpectrum (indefIntMatrixNeg b x w) :=
  Iff.rfl

/-- **Stenger's Eigenvalue Conjecture**: `StengerEigenvalueConjectureFor n` holds for every
`n ≥ 1`. -/
def StengerEigenvalueConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → StengerEigenvalueConjectureFor n

theorem stengerEigenvalueConjecture_def :
    StengerEigenvalueConjecture = (∀ n : ℕ, 1 ≤ n → StengerEigenvalueConjectureFor n) :=
  rfl

@[simp]
theorem stengerEigenvalueConjecture_iff :
    StengerEigenvalueConjecture ↔ ∀ n : ℕ, 1 ≤ n → StengerEigenvalueConjectureFor n :=
  Iff.rfl

end Conjecture

section LowRankPositiveSpectrum

/-- A `1 × 1` real matrix `M` has strictly positive real spectrum if and only if `0 < M 0 0`. -/
theorem hasPositiveRealSpectrum_fin_one_iff (M : Matrix (Fin 1) (Fin 1) ℝ) :
    HasPositiveRealSpectrum M ↔ 0 < M 0 0 := by
  rw [hasPositiveRealSpectrum_iff_charpoly]
  have hchar : M.charpoly = X - C (M 0 0) := by
    rw [Matrix.charpoly]
    simp [Matrix.det_unique, Matrix.charmatrix]
  simp only [hchar, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
  constructor
  · intro h
    simpa using h (M 0 0 : ℂ) rfl
  · rintro h z rfl
    simpa using h

/-- A `2 × 2` real matrix `M` has strictly positive real spectrum if `0 < M.trace` and
`0 < M.det`. -/
theorem hasPositiveRealSpectrum_fin_two_of_trace_pos_of_det_pos (M : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : 0 < M.trace) (hdet : 0 < M.det) :
    HasPositiveRealSpectrum M := by
  rw [hasPositiveRealSpectrum_iff_charpoly]
  intro z hz
  have h2 : M.charpoly = X ^ 2 - C M.trace * X + C M.det := Matrix.charpoly_fin_two M
  rw [h2, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Polynomial.aeval_C] at hz
  have hz' : (-z) ^ 2 + (M.trace : ℂ) * (-z) + (M.det : ℂ) = 0 := by
    have htrC : ((algebraMap ℝ ℂ) M.trace) = (M.trace : ℂ) := rfl
    have hdetC : ((algebraMap ℝ ℂ) M.det) = (M.det : ℂ) := rfl
    rw [htrC, hdetC] at hz
    linear_combination hz
  have hquad := (ODE.forall_re_neg_of_quadratic_iff M.trace M.det).mpr
    ⟨htr, hdet⟩ (-z) hz'
  simpa using hquad

/-- Cubic Routh–Hurwitz criterion for `HasPositiveRealSpectrum` on `3 × 3` real matrices. -/
theorem hasPositiveRealSpectrum_fin_three_of_routhHurwitz (M : Matrix (Fin 3) (Fin 3) ℝ)
    (htr : 0 < M.trace) (hdet : 0 < M.det)
    (hrh : M.det < M.trace * M.principalMinorSum 2) :
    HasPositiveRealSpectrum M := by
  rw [hasPositiveRealSpectrum_iff_charpoly]
  intro z hz
  have hchar := Matrix.aeval_charpoly_fin_three M z
  rw [hz] at hchar
  have hc : (-z) ^ 3 + (M.trace : ℂ) * (-z) ^ 2 +
      ((M.principalMinorSum 2 : ℝ) : ℂ) * (-z) + (M.det : ℂ) = 0 := by
    have h1 : (algebraMap ℝ ℂ) M.trace = (M.trace : ℂ) := rfl
    have h2 : (algebraMap ℝ ℂ) (M.principalMinorSum 2) = (M.principalMinorSum 2 : ℂ) := rfl
    have h3 : (algebraMap ℝ ℂ) M.det = (M.det : ℂ) := rfl
    rw [h1, h2, h3] at hchar
    linear_combination hchar
  have h3 := (Polynomial.forall_re_neg_of_cubic_iff_minimal M.trace (M.principalMinorSum 2)
    M.det).mpr ⟨htr, hdet, hrh⟩ (-z) hc
  simpa using h3

private lemma integral_pos_of_ae_pos_of_continuousOn {c d a b : ℝ} (hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) {w f : ℝ → ℝ}
    (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    (hf_cont : Continuous f)
    (hf_pos : ∀ t ∈ Set.Ioo c d, 0 < f t) :
    0 < ∫ t in c..d, f t * w t := by
  have hw_uIcc : IntervalIntegrable w volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hac.trans (hcd.le.trans hdb))]
    exact hw_int
  have hw_cd : IntervalIntegrable w volume c d :=
    hw_uIcc.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcd.le.trans hdb⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨hac.trans hcd.le, hdb⟩)))
  have hfw_int : IntervalIntegrable (fun t ↦ f t * w t) volume c d :=
    hw_cd.continuousOn_mul hf_cont.continuousOn
  have hw_cd_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo c d)), 0 < w t :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo hac hdb) hw_pos
  have hfw_pos_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo c d)), 0 < f t * w t := by
    filter_upwards [hw_cd_pos, ae_restrict_mem measurableSet_Ioo] with t hwt htm
    exact mul_pos (hf_pos t htm) hwt
  have hfw_pos_uIoc : ∀ᵐ t ∂(volume.restrict (Set.uIoc c d)), 0 < f t * w t := by
    rw [Set.uIoc_of_le hcd.le]
    exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc hfw_pos_Ioo
  have hfw_nn : 0 ≤ᵐ[volume.restrict (Set.uIoc c d)] fun t ↦ f t * w t :=
    hfw_pos_uIoc.mono fun _ ht ↦ ht.le
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hfw_nn hfw_int]
  refine ⟨hcd, ?_⟩
  have hsub_zero : volume (Set.Ioo c d \ (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d)) =
      0 := by
    have hcompl : ∀ᵐ t ∂(volume.restrict (Set.Ioo c d)),
        t ∈ Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d := by
      filter_upwards [hfw_pos_Ioo, ae_restrict_mem measurableSet_Ioo] with t ht htm
      exact ⟨Function.mem_support.mpr ht.ne', Set.Ioo_subset_Ioc_self htm⟩
    have hmeas : ∀ᵐ t ∂volume,
        t ∉ Set.Ioo c d \ (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d) := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hcompl
      filter_upwards [hcompl] with t ht hmem
      exact hmem.2 (ht hmem.1)
    exact measure_mono_null (fun t (ht : t ∈ Set.Ioo c d \
      (Function.support (fun s ↦ f s * w s) ∩ Set.Ioc c d)) ↦ by
      rw [Set.mem_ofPred_eq]; exact not_not.mpr ht) (ae_iff.mp hmeas)
  have hIoo_le : volume (Set.Ioo c d) ≤
      volume (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d) := by
    calc
      volume (Set.Ioo c d) ≤ volume (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d ∪
          (Set.Ioo c d \ (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d))) :=
        measure_mono (fun t ht ↦ by
          by_cases h : t ∈ Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d
          · exact Or.inl h
          · exact Or.inr ⟨ht, h⟩)
      _ ≤ volume (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d) +
          volume (Set.Ioo c d \ (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d)) :=
        measure_union_le _ _
      _ = volume (Function.support (fun t ↦ f t * w t) ∩ Set.Ioc c d) := by
        rw [hsub_zero, add_zero]
  exact lt_of_lt_of_le (by simpa [Real.volume_Ioo] using sub_pos.mpr hcd) hIoo_le

private lemma basis_fin_two_zero (x : Fin 2 → ℝ) (t : ℝ) :
    (Lagrange.basis Finset.univ x 0).eval t = (x 1 - t) / (x 1 - x 0) := by
  rw [Lagrange.basis]
  have hset : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [hset, Finset.prod_singleton, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [div_eq_mul_inv, mul_comm ((x 0 - x 1)⁻¹), ← neg_sub (x 1) t, ← neg_sub (x 1) (x 0), inv_neg,
    neg_mul_neg]

private lemma basis_fin_two_one (x : Fin 2 → ℝ) (t : ℝ) :
    (Lagrange.basis Finset.univ x 1).eval t = (t - x 0) / (x 1 - x 0) := by
  rw [Lagrange.basis]
  have hset : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [hset, Finset.prod_singleton, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv, mul_comm]

/-- For `n = 1` and ANY positive weight `w` on `(a, b)` and ANY interior node `x 0 ∈ (a, b)`,
`indefIntMatrixPos a x w` has strictly positive real spectrum. -/
theorem hasPositiveRealSpectrum_indefIntMatrixPos_one {a b : ℝ}
    {w : ℝ → ℝ} (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Ioo a b) :
    HasPositiveRealSpectrum (indefIntMatrixPos a x w) := by
  rw [hasPositiveRealSpectrum_fin_one_iff, indefIntMatrixPos_apply]
  have h1 : Lagrange.basis Finset.univ x 0 = 1 := by
    simp [Lagrange.basis_singleton (0 : Fin 1) (v := x)]
  rw [h1]
  simp only [Polynomial.eval_one]
  exact integral_pos_of_ae_pos_of_continuousOn hx.1 le_rfl hx.2.le hw_pos hw_int
    continuous_const fun _ _ ↦ zero_lt_one

/-- For `n = 1` and ANY positive weight `w` on `(a, b)` and ANY interior node `x 0 ∈ (a, b)`,
`indefIntMatrixNeg b x w` has strictly positive real spectrum. -/
theorem hasPositiveRealSpectrum_indefIntMatrixNeg_one {a b : ℝ}
    {w : ℝ → ℝ} (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Ioo a b) :
    HasPositiveRealSpectrum (indefIntMatrixNeg b x w) := by
  rw [hasPositiveRealSpectrum_fin_one_iff, indefIntMatrixNeg_apply]
  have h1 : Lagrange.basis Finset.univ x 0 = 1 := by
    simp [Lagrange.basis_singleton (0 : Fin 1) (v := x)]
  rw [h1]
  simp only [Polynomial.eval_one]
  exact integral_pos_of_ae_pos_of_continuousOn hx.2 hx.1.le le_rfl hw_pos hw_int
    continuous_const fun _ _ ↦ zero_lt_one

/-- **Unconditional rank-one theorem**: `StengerEigenvalueConjectureFor 1` holds unconditionally
under standard Lean axioms. -/
theorem stengerEigenvalueConjectureFor_one : StengerEigenvalueConjectureFor 1 := by
  intro a b _ w hw_pos hw_mom P h _ x _ hx_mem _
  have hw0 : IntegrableOn w (Set.Ioo a b) volume := by simpa using hw_mom 0
  exact ⟨hasPositiveRealSpectrum_indefIntMatrixPos_one hw_pos hw0 (hx_mem 0),
    hasPositiveRealSpectrum_indefIntMatrixNeg_one hw_pos hw0 (hx_mem 0)⟩

/-- For `n = 2`, ANY positive weight `w` on `(a, b)`, and ANY two ordered interior nodes
`a < x 0 < x 1 < b` (without even assuming orthogonality), `indefIntMatrixPos a x w` has
strictly positive trace, strictly positive determinant, and strictly positive real spectrum. -/
theorem hasPositiveRealSpectrum_indefIntMatrixPos_two {a b : ℝ}
    {w : ℝ → ℝ} (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    {x : Fin 2 → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo a b) :
    HasPositiveRealSpectrum (indefIntMatrixPos a x w) := by
  have hx01 : x 0 < x 1 := hx_mono (by decide)
  have ha0 : a < x 0 := (hx_mem 0).1
  have h1b : x 1 < b := (hx_mem 1).2
  have hab : a < b := ha0.trans (hx01.trans h1b)
  have hw_uIcc : IntervalIntegrable w volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  have hw_a0 : IntervalIntegrable w volume a (x 0) :=
    hw_uIcc.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ha0.le, (hx_mem 0).2.le⟩)))
  have hw_01 : IntervalIntegrable w volume (x 0) (x 1) :=
    hw_uIcc.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ha0.le, (hx_mem 0).2.le⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨(hx_mem 1).1.le, h1b.le⟩)))
  let l0 := Lagrange.basis Finset.univ x 0
  let l1 := Lagrange.basis Finset.univ x 1
  have hi00 : IntervalIntegrable (fun t ↦ l0.eval t * w t) volume a (x 0) :=
    hw_a0.continuousOn_mul l0.continuous.continuousOn
  have hi01 : IntervalIntegrable (fun t ↦ l0.eval t * w t) volume (x 0) (x 1) :=
    hw_01.continuousOn_mul l0.continuous.continuousOn
  have hi10 : IntervalIntegrable (fun t ↦ l1.eval t * w t) volume a (x 0) :=
    hw_a0.continuousOn_mul l1.continuous.continuousOn
  have hi11 : IntervalIntegrable (fun t ↦ l1.eval t * w t) volume (x 0) (x 1) :=
    hw_01.continuousOn_mul l1.continuous.continuousOn
  let I0 := ∫ t in a..(x 0), l0.eval t * w t
  let I1 := ∫ t in a..(x 0), l1.eval t * w t
  let J0 := ∫ t in (x 0)..(x 1), l0.eval t * w t
  let J1 := ∫ t in (x 0)..(x 1), l1.eval t * w t
  have h10 : indefIntMatrixPos a x w 1 0 = I0 + J0 := by
    rw [indefIntMatrixPos_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals hi00 hi01).symm
  have h11 : indefIntMatrixPos a x w 1 1 = I1 + J1 := by
    rw [indefIntMatrixPos_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals hi10 hi11).symm
  have hI0I1 : I0 + I1 = ∫ t in a..(x 0), w t := by
    rw [← intervalIntegral.integral_add hi00 hi10]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsum : l0 + l1 = 1 := by
      have := Lagrange.sum_basis (v := x) (s := Finset.univ) hx_mono.injective.injOn
        ⟨0, Finset.mem_univ _⟩
      simpa [l0, l1, Fin.sum_univ_two] using this
    have hev := congrArg (Polynomial.eval t) hsum
    simp only [Polynomial.eval_add, Polynomial.eval_one] at hev
    linear_combination (w t) * hev
  have hw0_pos : 0 < ∫ t in a..(x 0), w t := by
    simpa using integral_pos_of_ae_pos_of_continuousOn ha0 le_rfl (hx_mem 0).2.le hw_pos hw_int
      continuous_const fun _ _ ↦ zero_lt_one
  have hI0_pos : 0 < I0 := by
    have hfun : (fun t ↦ l0.eval t * w t) =
        fun t ↦ ((x 1 - t) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_zero]
    rw [show I0 = ∫ t in a..(x 0), l0.eval t * w t from rfl, hfun]
    refine integral_pos_of_ae_pos_of_continuousOn ha0 le_rfl (hx_mem 0).2.le hw_pos hw_int
      ((continuous_const.sub continuous_id).div_const _) fun t ht ↦ ?_
    exact div_pos (by linarith [ht.2, hx01]) (by linarith)
  have hI1_neg : I1 < 0 := by
    have hfun : (fun t ↦ -(l1.eval t * w t)) =
        fun t ↦ ((x 0 - t) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_one]; ring
    have hneg_pos : 0 < -I1 := by
      rw [show I1 = ∫ t in a..(x 0), l1.eval t * w t from rfl, ← intervalIntegral.integral_neg,
        hfun]
      refine integral_pos_of_ae_pos_of_continuousOn ha0 le_rfl (hx_mem 0).2.le hw_pos hw_int
        ((continuous_const.sub continuous_id).div_const _) fun t ht ↦ ?_
      exact div_pos (by linarith [ht.2]) (by linarith)
    linarith
  have hJ0_pos : 0 < J0 := by
    have hfun : (fun t ↦ l0.eval t * w t) =
        fun t ↦ ((x 1 - t) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_zero]
    rw [show J0 = ∫ t in (x 0)..(x 1), l0.eval t * w t from rfl, hfun]
    refine integral_pos_of_ae_pos_of_continuousOn hx01 ha0.le h1b.le hw_pos hw_int
      ((continuous_const.sub continuous_id).div_const _) fun t ht ↦ ?_
    exact div_pos (by linarith [ht.2]) (by linarith)
  have hJ1_pos : 0 < J1 := by
    have hfun : (fun t ↦ l1.eval t * w t) =
        fun t ↦ ((t - x 0) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_one]
    rw [show J1 = ∫ t in (x 0)..(x 1), l1.eval t * w t from rfl, hfun]
    refine integral_pos_of_ae_pos_of_continuousOn hx01 ha0.le h1b.le hw_pos hw_int
      ((continuous_id.sub continuous_const).div_const _) fun t ht ↦ ?_
    exact div_pos (by linarith [ht.1]) (by linarith)
  have htr : 0 < (indefIntMatrixPos a x w).trace := by
    rw [Matrix.trace_fin_two, h11, indefIntMatrixPos_apply]
    change 0 < I0 + (I1 + J1)
    linarith
  have hdet : 0 < (indefIntMatrixPos a x w).det := by
    rw [Matrix.det_fin_two, h10, h11, indefIntMatrixPos_apply, indefIntMatrixPos_apply]
    change 0 < I0 * (I1 + J1) - I1 * (I0 + J0)
    have hident : I0 * (I1 + J1) - I1 * (I0 + J0) = I0 * J1 + (-I1) * J0 := by ring
    rw [hident]
    nlinarith
  exact hasPositiveRealSpectrum_fin_two_of_trace_pos_of_det_pos _ htr hdet

/-- For `n = 2`, ANY positive weight `w` on `(a, b)`, and ANY two ordered interior nodes
`a < x 0 < x 1 < b`, `indefIntMatrixNeg b x w` has strictly positive real spectrum. -/
theorem hasPositiveRealSpectrum_indefIntMatrixNeg_two {a b : ℝ}
    {w : ℝ → ℝ} (hw_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), 0 < w t)
    (hw_int : IntegrableOn w (Set.Ioo a b) volume)
    {x : Fin 2 → ℝ} (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo a b) :
    HasPositiveRealSpectrum (indefIntMatrixNeg b x w) := by
  have hx01 : x 0 < x 1 := hx_mono (by decide)
  have ha0 : a < x 0 := (hx_mem 0).1
  have h1b : x 1 < b := (hx_mem 1).2
  have hab : a < b := ha0.trans (hx01.trans h1b)
  have hw_uIcc : IntervalIntegrable w volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  have hw_01 : IntervalIntegrable w volume (x 0) (x 1) :=
    hw_uIcc.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ha0.le, (hx_mem 0).2.le⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨(hx_mem 1).1.le, h1b.le⟩)))
  have hw_1b : IntervalIntegrable w volume (x 1) b :=
    hw_uIcc.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨(hx_mem 1).1.le, h1b.le⟩)) Set.right_mem_uIcc)
  let l0 := Lagrange.basis Finset.univ x 0
  let l1 := Lagrange.basis Finset.univ x 1
  have hi0_01 : IntervalIntegrable (fun t ↦ l0.eval t * w t) volume (x 0) (x 1) :=
    hw_01.continuousOn_mul l0.continuous.continuousOn
  have hi0_1b : IntervalIntegrable (fun t ↦ l0.eval t * w t) volume (x 1) b :=
    hw_1b.continuousOn_mul l0.continuous.continuousOn
  have hi1_01 : IntervalIntegrable (fun t ↦ l1.eval t * w t) volume (x 0) (x 1) :=
    hw_01.continuousOn_mul l1.continuous.continuousOn
  have hi1_1b : IntervalIntegrable (fun t ↦ l1.eval t * w t) volume (x 1) b :=
    hw_1b.continuousOn_mul l1.continuous.continuousOn
  let J0 := ∫ t in (x 0)..(x 1), l0.eval t * w t
  let J1 := ∫ t in (x 0)..(x 1), l1.eval t * w t
  let K0 := ∫ t in (x 1)..b, l0.eval t * w t
  let K1 := ∫ t in (x 1)..b, l1.eval t * w t
  have h00 : indefIntMatrixNeg b x w 0 0 = J0 + K0 := by
    rw [indefIntMatrixNeg_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals hi0_01 hi0_1b).symm
  have h01 : indefIntMatrixNeg b x w 0 1 = J1 + K1 := by
    rw [indefIntMatrixNeg_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals hi1_01 hi1_1b).symm
  have hK0K1 : K0 + K1 = ∫ t in (x 1)..b, w t := by
    rw [← intervalIntegral.integral_add hi0_1b hi1_1b]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsum : l0 + l1 = 1 := by
      have := Lagrange.sum_basis (v := x) (s := Finset.univ) hx_mono.injective.injOn
        ⟨0, Finset.mem_univ _⟩
      simpa [l0, l1, Fin.sum_univ_two] using this
    have hev := congrArg (Polynomial.eval t) hsum
    simp only [Polynomial.eval_add, Polynomial.eval_one] at hev
    linear_combination (w t) * hev
  have hw1_pos : 0 < ∫ t in (x 1)..b, w t := by
    simpa using integral_pos_of_ae_pos_of_continuousOn h1b (hx_mem 1).1.le le_rfl hw_pos hw_int
      continuous_const fun _ _ ↦ zero_lt_one
  have hJ0_pos : 0 < J0 := by
    have hfun : (fun t ↦ l0.eval t * w t) =
        fun t ↦ ((x 1 - t) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_zero]
    rw [show J0 = ∫ t in (x 0)..(x 1), l0.eval t * w t from rfl, hfun]
    refine integral_pos_of_ae_pos_of_continuousOn hx01 ha0.le h1b.le hw_pos hw_int
      ((continuous_const.sub continuous_id).div_const _) fun t ht ↦ ?_
    exact div_pos (by linarith [ht.2]) (by linarith)
  have hJ1_pos : 0 < J1 := by
    have hfun : (fun t ↦ l1.eval t * w t) =
        fun t ↦ ((t - x 0) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_one]
    rw [show J1 = ∫ t in (x 0)..(x 1), l1.eval t * w t from rfl, hfun]
    refine integral_pos_of_ae_pos_of_continuousOn hx01 ha0.le h1b.le hw_pos hw_int
      ((continuous_id.sub continuous_const).div_const _) fun t ht ↦ ?_
    exact div_pos (by linarith [ht.1]) (by linarith)
  have hK0_neg : K0 < 0 := by
    have hfun : (fun t ↦ -(l0.eval t * w t)) =
        fun t ↦ ((t - x 1) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_zero]; ring
    have hneg_pos : 0 < -K0 := by
      rw [show K0 = ∫ t in (x 1)..b, l0.eval t * w t from rfl, ← intervalIntegral.integral_neg,
        hfun]
      refine integral_pos_of_ae_pos_of_continuousOn h1b (hx_mem 1).1.le le_rfl hw_pos hw_int
        ((continuous_id.sub continuous_const).div_const _) fun t ht ↦ ?_
      exact div_pos (by linarith [ht.1]) (by linarith)
    linarith
  have hK1_pos : 0 < K1 := by
    have hfun : (fun t ↦ l1.eval t * w t) =
        fun t ↦ ((t - x 0) / (x 1 - x 0)) * w t := funext fun t ↦ by
      rw [basis_fin_two_one]
    rw [show K1 = ∫ t in (x 1)..b, l1.eval t * w t from rfl, hfun]
    refine integral_pos_of_ae_pos_of_continuousOn h1b (hx_mem 1).1.le le_rfl hw_pos hw_int
      ((continuous_id.sub continuous_const).div_const _) fun t ht ↦ ?_
    exact div_pos (by linarith [ht.1, hx01]) (by linarith)
  have htr : 0 < (indefIntMatrixNeg b x w).trace := by
    rw [Matrix.trace_fin_two, h00, indefIntMatrixNeg_apply]
    change 0 < (J0 + K0) + K1
    linarith
  have hdet : 0 < (indefIntMatrixNeg b x w).det := by
    rw [Matrix.det_fin_two, h00, h01, indefIntMatrixNeg_apply, indefIntMatrixNeg_apply]
    change 0 < (J0 + K0) * K1 - (J1 + K1) * K0
    have hident : (J0 + K0) * K1 - (J1 + K1) * K0 = J0 * K1 + J1 * (-K0) := by ring
    rw [hident]
    nlinarith
  exact hasPositiveRealSpectrum_fin_two_of_trace_pos_of_det_pos _ htr hdet

/-- **Unconditional rank-two theorem**: `StengerEigenvalueConjectureFor 2` holds unconditionally
under standard Lean axioms. -/
theorem stengerEigenvalueConjectureFor_two : StengerEigenvalueConjectureFor 2 := by
  intro a b _ w hw_pos hw_mom P h _ x hx_mono hx_mem _
  have hw0 : IntegrableOn w (Set.Ioo a b) volume := by simpa using hw_mom 0
  exact ⟨hasPositiveRealSpectrum_indefIntMatrixPos_two hw_pos hw0 hx_mono hx_mem,
    hasPositiveRealSpectrum_indefIntMatrixNeg_two hw_pos hw0 hx_mono hx_mem⟩

end LowRankPositiveSpectrum

end Collocation
