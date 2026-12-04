/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Newton Transformation Tensors, Piola Identity, and Shift Polynomials

This file develops the Newton transformation tensors $T_m(A)$ (`TauCeti.PDE.newtonMatrix`),
their generating-function identities, the divergence-free Piola identity
$\sum_i \partial_i (T_m(D^2 u))_{ij} = 0$, and the real-rootedness and path-connectedness of
the strict Gårding cones $\Gamma_k$ via `TauCeti.PDE.shiftSymmPoly`.

## Main declarations

* `TauCeti.PDE.newtonMatrix`, `TauCeti.PDE.newtonMatrix_eq_sum`,
  `TauCeti.PDE.det_one_add_smul`, `TauCeti.PDE.one_add_smul_mul_sum_newtonMatrix`,
  `TauCeti.PDE.adjugate_one_add_smul`, `TauCeti.PDE.trace_newtonMatrix_mul`,
  `TauCeti.PDE.hasDerivAt_elemSymmMatrix_add_smul`, `TauCeti.PDE.trace_newtonMatrix`,
  `TauCeti.PDE.elemSymmMatrix_add_smul_one`.
* `TauCeti.PDE.sum_fderiv_newtonMatrix_hessianMatrix_eq_zero`: divergence-free Piola identity
  for $T_m(D^2 u)$.
* `TauCeti.PDE.IsStrictKAdmissibleMatrix`, `TauCeti.PDE.isStrictKAdmissibleMatrix_iff`,
  `TauCeti.PDE.isStrictKAdmissibleMatrix_one_matrix`,
  `TauCeti.PDE.not_isStrictKAdmissibleMatrix_zero`: open Gårding cone $\Gamma_k$ and witnesses.
* `TauCeti.PDE.shiftSymmPoly`, `TauCeti.PDE.card_roots_shiftSymmPoly`,
  `TauCeti.PDE.isStrictKAdmissibleMatrix_iff_roots_neg`,
  `TauCeti.PDE.isKAdmissibleMatrix_iff_roots_nonpos`,
  `TauCeti.PDE.IsKAdmissibleMatrix.add_pos_smul_one`,
  `TauCeti.PDE.exists_shift_on_boundary_of_not_isKAdmissible`,
  `TauCeti.PDE.existsUnique_shift_on_boundary_of_not_isKAdmissible`,
  `TauCeti.PDE.exists_path_in_strictKAdmissible`: real-rootedness and path-connectedness of
  $\Gamma_k$.
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.Operator

namespace TauCeti.PDE

section NewtonMatrixAlgebra

variable {N : ℕ}

private lemma eval_finset_sum {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma finset_sum_coeff {ι R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R n) f s

/-- The $m$-th Newton transformation tensor $T_m(A) = \partial S_{m+1}(A) / \partial A$, defined
recursively by $T_0(A) = I$ and $T_{m+1}(A) = S_{m+1}(A) I - A T_m(A)$. -/
@[expose] noncomputable def newtonMatrix :
    ℕ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ
  | 0, _ => 1
  | m + 1, A => elemSymmMatrix (m + 1) A • (1 : Matrix (Fin N) (Fin N) ℝ) - A * newtonMatrix m A

/-- The $0$-th Newton transformation tensor is the identity matrix: $T_0(A) = I_N$. -/
@[simp]
theorem newtonMatrix_zero (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonMatrix 0 A = 1 := rfl

/-- Recursive step for the Newton transformation tensor:
$T_{m+1}(A) = S_{m+1}(A) I_N - A T_m(A)$. -/
theorem newtonMatrix_succ (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonMatrix (m + 1) A =
      elemSymmMatrix (m + 1) A • (1 : Matrix (Fin N) (Fin N) ℝ) - A * newtonMatrix m A := rfl

/-- Explicit polynomial expansion $T_m(A) = \sum_{j=0}^m (-1)^j S_{m-j}(A) A^j$. -/
theorem newtonMatrix_eq_sum (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonMatrix m A =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j * elemSymmMatrix (m - j) A) • A ^ j := by
  induction m with
  | zero => simp [newtonMatrix]
  | succ m ih =>
    rw [newtonMatrix_succ, ih, Finset.mul_sum, Finset.sum_range_succ' (n := m + 1)]
    simp only [Nat.sub_zero, pow_zero, one_mul, sub_eq_add_neg, add_comm]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, ← pow_succ', Nat.succ_sub_succ, ← neg_smul]
    congr 1
    rw [pow_succ']
    ring

/-- Every Newton transformation tensor $T_m(A)$ commutes with $A$. -/
theorem newtonMatrix_comm (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    A * newtonMatrix m A = newtonMatrix m A * A := by
  rw [newtonMatrix_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Commute.pow_right (Commute.refl A) j]

/-- Invariance of the $k$-th elementary symmetric invariant under transposition:
$S_k(A^\top) = S_k(A)$. -/
theorem elemSymmMatrix_transpose (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k Aᵀ = elemSymmMatrix k A := by
  by_cases hk : k ≤ N
  · rw [elemSymmMatrix_of_le hk, elemSymmMatrix_of_le hk, Matrix.charpoly_transpose]
  · rw [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hk), elemSymmMatrix_of_gt (Nat.lt_of_not_ge hk)]

/-- Transposition commutes with forming the $m$-th Newton transformation tensor:
$T_m(A)^\top = T_m(A^\top)$. -/
theorem newtonMatrix_transpose (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (newtonMatrix m A)ᵀ = newtonMatrix m Aᵀ := by
  induction m with
  | zero => simp [newtonMatrix]
  | succ m ih =>
    rw [newtonMatrix_succ, newtonMatrix_succ, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, ih, ← newtonMatrix_comm,
      elemSymmMatrix_transpose]

/-- The $m$-th Newton transformation tensor of a real symmetric (Hermitian) matrix is symmetric
(Hermitian). -/
theorem newtonMatrix_isHermitian (m : ℕ) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (newtonMatrix m A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, newtonMatrix_transpose]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  rw [hA]

/-- Cayley–Hamilton identity in Newton form: $T_N(A) = 0$. -/
theorem newtonMatrix_self (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonMatrix N A = 0 := by
  rw [newtonMatrix_eq_sum]
  have hch := Matrix.aeval_self_charpoly A
  have hdeg : A.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim]
  rw [Polynomial.aeval_eq_sum_range' (n := N + 1) (by omega)] at hch
  have hterm : ∀ j ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ j * elemSymmMatrix (N - j) A) • A ^ j =
        (-1 : ℝ) ^ N • (A.charpoly.coeff j • A ^ j) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [elemSymmMatrix_of_le (Nat.sub_le N j), Nat.sub_sub_self hjN, smul_smul, ← mul_assoc,
      ← pow_add, show j + (N - j) = N by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
  have hch' : ∑ i ∈ Finset.range (N + 1), A.charpoly.coeff i • A ^ i = 0 := by
    simpa [Algebra.smul_def] using hch
  rw [hch', smul_zero]

/-- Elementary symmetric generating function: $\det(I + s A) = \sum_{m=0}^N s^m S_m(A)$. -/
theorem det_one_add_smul (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    (1 + s • A).det = ∑ m ∈ Finset.range (N + 1), s ^ m * elemSymmMatrix m A := by
  by_cases hs : s = 0
  · subst hs
    rw [zero_smul, add_zero, Matrix.det_one, Finset.sum_range_succ']
    simp
  · have h1 : (1 + s • A) = (-s) • (-(s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) - A) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
        smul_eq_mul]
      field_simp [hs]
      ring
    rw [h1, Matrix.det_smul, Fintype.card_fin]
    have heval : (-(s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) - A).det =
        A.charpoly.eval (-s⁻¹) := by
      rw [Matrix.eval_charpoly]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
    rw [heval, Polynomial.eval_eq_sum_range' (n := N + 1)
      (by simp [Matrix.charpoly_natDegree_eq_dim])]
    rw [Finset.mul_sum]
    have hbij : ∑ x ∈ Finset.range (N + 1), (-s) ^ N * (A.charpoly.coeff x * (-s⁻¹) ^ x) =
        ∑ m ∈ Finset.range (N + 1),
          (-s) ^ N * (A.charpoly.coeff (N - m) * (-s⁻¹) ^ (N - m)) := by
      refine Finset.sum_bij (fun x _ ↦ N - x) ?_ ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
      · intro x₁ hx₁ x₂ hx₂ h
        have h1' := Finset.mem_range.mp hx₁
        have h2' := Finset.mem_range.mp hx₂
        omega
      · intro m hm
        exact ⟨N - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
          Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩
      · intro x hx
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]
    rw [hbij]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [elemSymmMatrix_of_le hmN]
    have hpow : (-s) ^ N * (-s⁻¹) ^ (N - m) = (-1 : ℝ) ^ m * s ^ m := by
      rw [neg_eq_neg_one_mul s, neg_eq_neg_one_mul s⁻¹, mul_pow, mul_pow, inv_pow]
      have hsn : s ^ N * (s ^ (N - m))⁻¹ = s ^ m := by
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hs), ← pow_add, Nat.add_sub_of_le hmN]
      have hneg : (-1 : ℝ) ^ N * (-1 : ℝ) ^ (N - m) = (-1 : ℝ) ^ m := by
        rw [← pow_add, show N + (N - m) = 2 * (N - m) + m by omega, pow_add, pow_mul]
        norm_num
      calc (-1 : ℝ) ^ N * s ^ N * ((-1 : ℝ) ^ (N - m) * (s ^ (N - m))⁻¹)
          = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ (N - m)) * (s ^ N * (s ^ (N - m))⁻¹) := by ring
        _ = (-1 : ℝ) ^ m * s ^ m := by rw [hneg, hsn]
    calc (-s) ^ N * (A.charpoly.coeff (N - m) * (-s⁻¹) ^ (N - m))
        = ((-s) ^ N * (-s⁻¹) ^ (N - m)) * A.charpoly.coeff (N - m) := by ring
      _ = s ^ m * ((-1 : ℝ) ^ m * A.charpoly.coeff (N - m)) := by rw [hpow]; ring

/-- Fundamental Newton generating identity:
$(I + s A) \sum_{m=0}^{N-1} s^m T_m(A) = \det(I + s A) I$. -/
theorem one_add_smul_mul_sum_newtonMatrix (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    (1 + s • A) * ∑ m ∈ Finset.range N, s ^ m • newtonMatrix m A =
      (1 + s • A).det • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [det_one_add_smul]
  rcases N with _ | n
  · exact Subsingleton.elim _ _
  · rw [add_mul, one_mul, Matrix.smul_mul, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_range_succ' (f := fun m ↦ s ^ m • newtonMatrix m A) n]
    rw [Finset.sum_range_succ (f := fun m ↦ s • (A * (s ^ m • newtonMatrix m A))) n]
    simp only [pow_zero, one_smul, newtonMatrix_zero]
    have hshift :
        (∑ k ∈ Finset.range n, s ^ (k + 1) • newtonMatrix (k + 1) A + 1) +
        (∑ k ∈ Finset.range n, s • (A * (s ^ k • newtonMatrix k A)) +
          s • (A * (s ^ n • newtonMatrix n A))) =
        1 + ∑ k ∈ Finset.range n, s ^ (k + 1) •
              (newtonMatrix (k + 1) A + A * newtonMatrix k A) +
          s ^ (n + 1) • (A * newtonMatrix n A) := by
      have h1 : ∀ k ∈ Finset.range n,
          s • (A * (s ^ k • newtonMatrix k A)) = s ^ (k + 1) • (A * newtonMatrix k A) := by
        intro k _; rw [Matrix.mul_smul, smul_smul, ← pow_succ']
      have h2 : s • (A * (s ^ n • newtonMatrix n A)) =
          s ^ (n + 1) • (A * newtonMatrix n A) := by
        rw [Matrix.mul_smul, smul_smul, ← pow_succ']
      rw [Finset.sum_congr rfl h1, h2]
      have h3 : ∑ k ∈ Finset.range n, s ^ (k + 1) • newtonMatrix (k + 1) A +
          ∑ k ∈ Finset.range n, s ^ (k + 1) • (A * newtonMatrix k A) =
          ∑ k ∈ Finset.range n, s ^ (k + 1) •
            (newtonMatrix (k + 1) A + A * newtonMatrix k A) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (smul_add _ _ _).symm
      rw [← h3]
      abel
    rw [hshift]
    have hstep : ∀ k ∈ Finset.range n,
        newtonMatrix (k + 1) A + A * newtonMatrix k A =
          elemSymmMatrix (k + 1) A • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      intro k _; rw [newtonMatrix_succ, sub_add_cancel]
    have htop : A * newtonMatrix n A =
        elemSymmMatrix (n + 1) A • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      have h0 := newtonMatrix_self A
      rw [newtonMatrix_succ, sub_eq_zero] at h0
      exact h0.symm
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hstep k hk, smul_smul], htop, smul_smul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (n := n)]
    rw [add_smul, add_smul, Finset.sum_smul]
    simp only [pow_zero, elemSymmMatrix_zero, one_mul, one_smul]
    abel

/-- Polynomial identity for the adjugate:
$\mathrm{adj}(I + s A) = \sum_{m=0}^{N-1} s^m T_m(A)$ for all $A$ and $s \in \mathbb{R}$. -/
theorem adjugate_one_add_smul (A : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    (1 + s • A).adjugate = ∑ m ∈ Finset.range N, s ^ m • newtonMatrix m A := by
  ext i j
  let pL : Polynomial ℝ :=
    (Matrix.of fun a b ↦ (Polynomial.C ((1 : Matrix (Fin N) (Fin N) ℝ) a b) +
      Polynomial.X * Polynomial.C (A a b))).adjugate i j
  let pR : Polynomial ℝ :=
    ∑ m ∈ Finset.range N, Polynomial.C (newtonMatrix m A i j) * Polynomial.X ^ m
  have hpL : ∀ t : ℝ, pL.eval t = (1 + t • A).adjugate i j := by
    intro t
    have hmap := RingHom.map_adjugate (Polynomial.evalRingHom t)
      (Matrix.of fun a b ↦ Polynomial.C ((1 : Matrix (Fin N) (Fin N) ℝ) a b) +
        Polynomial.X * Polynomial.C (A a b))
    have heq := congrArg (fun M ↦ M i j) hmap
    have hM : (Polynomial.evalRingHom t).mapMatrix
        (Matrix.of fun a b ↦ Polynomial.C ((1 : Matrix (Fin N) (Fin N) ℝ) a b) +
          Polynomial.X * Polynomial.C (A a b)) = 1 + t • A := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hM] at heq
    simpa only [pL, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom] using heq
  have hpR : ∀ t : ℝ, pR.eval t = (∑ m ∈ Finset.range N, t ^ m • newtonMatrix m A) i j := by
    intro t
    simp only [pR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [← hpL s, ← hpR s]
  congr 1
  apply Polynomial.funext
  have hcont : Continuous fun t : ℝ ↦ (1 + t • A).det := by
    rw [show (fun t : ℝ ↦ (1 + t • A).det) =
      fun t : ℝ ↦ ∑ m ∈ Finset.range (N + 1), t ^ m * elemSymmMatrix m A from
      funext (det_one_add_smul A)]
    fun_prop
  have hdet0 : (1 + (0 : ℝ) • A).det ≠ 0 := by simp
  have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t • A).det ≠ 0 :=
    hcont.continuousAt.eventually_ne hdet0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen
  have hinf : Set.Infinite {t : ℝ | pL.eval t = pR.eval t} := by
    refine (Set.Ioo_infinite (neg_lt_self hδ)).mono fun t ht ↦ ?_
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ht
    have hne : (1 + t • A).det ≠ 0 := hball hdist
    have hmul : (1 + t • A) * (1 + t • A).adjugate =
        (1 + t • A) * ∑ m ∈ Finset.range N, t ^ m • newtonMatrix m A := by
      rw [Matrix.mul_adjugate, one_add_smul_mul_sum_newtonMatrix]
    have hunit : IsUnit (1 + t • A) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have heqM : (1 + t • A).adjugate = ∑ m ∈ Finset.range N, t ^ m • newtonMatrix m A :=
      hunit.mul_left_cancel hmul
    change pL.eval t = pR.eval t
    rw [hpL t, hpR t, heqM]
  have hzero : pL - pR = 0 := by
    by_contra hne
    have hfin : {t : ℝ | (pL - pR).eval t = 0}.Finite :=
      (pL - pR).roots.toFinset.finite_toSet.subset fun t ht ↦ by
        simpa [Polynomial.mem_roots hne] using ht
    exact hinf (hfin.subset fun t ht ↦ by
      change (pL - pR).eval t = 0
      rw [Polynomial.eval_sub, sub_eq_zero]
      exact ht)
  exact fun t ↦ congrArg (Polynomial.eval t) (sub_eq_zero.mp hzero)

/-- Scalar polynomial identity for entries of `adjugate (1 + s • A)` and `det (1 + s • A)`:
extracting coefficients of a polynomial in $s$. -/
private lemma eq_of_sum_pow_eq {M : ℕ} {a b : ℕ → ℝ}
    (h : ∀ s : ℝ, ∑ m ∈ Finset.range M, s ^ m * a m = ∑ m ∈ Finset.range M, s ^ m * b m) :
    ∀ m < M, a m = b m := by
  let pa : Polynomial ℝ := ∑ m ∈ Finset.range M, Polynomial.C (a m) * Polynomial.X ^ m
  let pb : Polynomial ℝ := ∑ m ∈ Finset.range M, Polynomial.C (b m) * Polynomial.X ^ m
  have hp : pa = pb := Polynomial.funext fun s ↦ by
    simp only [pa, pb, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    simpa [mul_comm] using h s
  intro m hm
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff m) hp
  simp only [pa, pb, finset_sum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  simpa [Finset.mem_range.mpr hm] using hc

/-- Euler trace identity: $\mathrm{tr}(T_m(A) A) = (m + 1) S_{m+1}(A)$. -/
theorem trace_newtonMatrix_mul (m : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    (newtonMatrix m A * A).trace = ((m + 1 : ℕ) : ℝ) * elemSymmMatrix (m + 1) A := by
  by_cases hm : m < N
  · have hd : ∀ s : ℝ,
        HasDerivAt (fun t : ℝ ↦ (1 + t • A).det)
          ((1 + s • A).adjugate * A).trace s := by
      intro s
      have h1 : HasFDerivAt (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ)
          (fderiv ℝ Matrix.det (1 + s • A)) (1 + s • A) :=
        (Matrix.differentiable_det (1 + s • A)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℝ) + t • A) A s :=
        (((hasDerivAt_id s).smul_const A).const_add (1 : Matrix (Fin N) (Fin N) ℝ)).congr_deriv
          (one_smul ℝ A)
      have hcomp := h1.comp_hasDerivAt s h2
      exact hcomp.congr_deriv (Matrix.fderiv_det_apply_adjugate _ _)
    have hd2 : ∀ s : ℝ,
        HasDerivAt (fun t : ℝ ↦ (1 + t • A).det)
          (∑ j ∈ Finset.range N, s ^ j * (((j + 1 : ℕ) : ℝ) * elemSymmMatrix (j + 1) A)) s := by
      intro s
      have hfun : (fun t : ℝ ↦ (1 + t • A).det) =
          fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1), t ^ j * elemSymmMatrix j A :=
        funext (det_one_add_smul A)
      rw [hfun]
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1), t ^ j * elemSymmMatrix j A)
          (∑ j ∈ Finset.range (N + 1), ((j : ℝ) * s ^ (j - 1)) * elemSymmMatrix j A) s :=
        HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow j s).mul_const _
      convert hsum using 1
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.add_sub_cancel]
      ring
    have heq : ∀ s : ℝ,
        ∑ j ∈ Finset.range N, s ^ j * (newtonMatrix j A * A).trace =
          ∑ j ∈ Finset.range N, s ^ j * (((j + 1 : ℕ) : ℝ) * elemSymmMatrix (j + 1) A) := by
      intro s
      have hu := (hd s).unique (hd2 s)
      rw [adjugate_one_add_smul, Finset.sum_mul, Matrix.trace_sum] at hu
      simpa [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using hu
    exact eq_of_sum_pow_eq heq m hm
  · have hmN : N ≤ m := Nat.le_of_not_lt hm
    have hT : ∀ r, N ≤ r → newtonMatrix r A = 0 := by
      intro r
      induction r with
      | zero =>
        intro hN0
        have hN0' : N = 0 := Nat.eq_zero_of_le_zero hN0
        subst hN0'; exact Subsingleton.elim _ _
      | succ r ih =>
        intro hr
        by_cases hEq : r + 1 = N
        · rw [hEq]; exact newtonMatrix_self A
        · rw [newtonMatrix_succ, elemSymmMatrix_of_gt (by omega), zero_smul, zero_sub,
            ih (by omega), Matrix.mul_zero, neg_zero]
    rw [hT m hmN, Matrix.zero_mul, Matrix.trace_zero, elemSymmMatrix_of_gt (by omega), mul_zero]

/-- Vandermonde inversion formula: for $m \le N$, $S_m(A)$ is a fixed linear combination of
$\det(I + a A)$ for $a = 0, 1, \dots, N$. -/
private lemma exists_vandermonde_weights (m : ℕ) (hm : m ≤ N) :
    ∃ w : Fin (N + 1) → ℝ, ∀ A : Matrix (Fin N) (Fin N) ℝ,
      elemSymmMatrix m A = ∑ a : Fin (N + 1), w a * (1 + (a : ℝ) • A).det := by
  let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.vandermonde fun a : Fin (N + 1) ↦ (a : ℝ)
  have hdetV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  have hmul : ∀ A : Matrix (Fin N) (Fin N) ℝ,
      V *ᵥ (fun r : Fin (N + 1) ↦ elemSymmMatrix r A) =
        fun a : Fin (N + 1) ↦ (1 + (a : ℝ) • A).det := by
    intro A; ext a
    simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde, Matrix.of_apply, det_one_add_smul]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (a : ℝ) ^ r * elemSymmMatrix r A)]
  refine ⟨fun a ↦ V⁻¹ ⟨m, Nat.lt_succ_of_le hm⟩ a, fun A ↦ ?_⟩
  have hinv := congrFun (congrArg (fun M ↦ M *ᵥ fun r : Fin (N + 1) ↦ elemSymmMatrix r A)
    (Matrix.nonsing_inv_mul V hdetV)) ⟨m, Nat.lt_succ_of_le hm⟩
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hmul A] at hinv
  exact hinv.symm

/-- Directional derivative of $S_{m+1}$ for $m < N$:
$\frac{d}{dt} S_{m+1}(A + t B)\big|_{t=0} = \mathrm{tr}(T_m(A) B)$. -/
theorem hasDerivAt_elemSymmMatrix_add_smul (m : ℕ) (hm : m < N)
    (A B : Matrix (Fin N) (Fin N) ℝ) :
    HasDerivAt (fun t : ℝ ↦ elemSymmMatrix (m + 1) (A + t • B))
      ((newtonMatrix m A * B).trace) 0 := by
  have hpoly : ∀ k ≤ N, DifferentiableAt ℝ (fun t : ℝ ↦ elemSymmMatrix k (A + t • B)) 0 := by
    intro k hk
    obtain ⟨w, hw⟩ := exists_vandermonde_weights (N := N) k hk
    rw [show (fun t : ℝ ↦ elemSymmMatrix k (A + t • B)) =
      fun t : ℝ ↦ ∑ a : Fin (N + 1), w a * (1 + (a : ℝ) • (A + t • B)).det from
      funext fun t ↦ hw _]
    refine DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.const_mul ?_ _
    have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℝ) +
        (a : ℝ) • (A + t • B)) 0 := by
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ A + t • B) 0 :=
        (differentiableAt_const A).add (differentiableAt_id.smul_const B)
      exact (differentiableAt_const _).add (h1.const_smul (a : ℝ))
    exact (Matrix.differentiable_det _).comp 0 hlin
  have hd_lhs : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 + s • (A + t • B)).det)
        (∑ j ∈ Finset.range (N + 1),
          s ^ j * deriv (fun t : ℝ ↦ elemSymmMatrix j (A + t • B)) 0) 0 := by
    intro s
    rw [show (fun t : ℝ ↦ (1 + s • (A + t • B)).det) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1), s ^ j * elemSymmMatrix j (A + t • B) from
      funext fun t ↦ det_one_add_smul (A + t • B) s]
    exact HasDerivAt.fun_sum fun j hj ↦
      (hpoly j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).hasDerivAt.const_mul (s ^ j)
  have hd_rhs : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ (1 + s • (A + t • B)).det)
        ((1 + s • A).adjugate * (s • B)).trace 0 := by
    intro s
    have h1 := (Matrix.differentiable_det (1 + s • A)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℝ) + s • (A + t • B))
        (s • B) 0 := by
      have hlin : (fun t : ℝ ↦ (1 : Matrix (Fin N) (Fin N) ℝ) + s • (A + t • B)) =
          fun t : ℝ ↦ (1 + s • A) + t • (s • B) := by
        funext t; rw [smul_add, add_assoc, smul_comm]
      rw [hlin]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const (s • B)).const_add (1 + s • A)).congr_deriv
        (one_smul ℝ (s • B))
    have hcomp := h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp only [zero_smul, add_zero])
    exact hcomp.congr_deriv (Matrix.fderiv_det_apply_adjugate _ _)
  have hsum_eq : ∀ s : ℝ,
      ∑ j ∈ Finset.range (N + 1), s ^ j * deriv (fun t : ℝ ↦ elemSymmMatrix j (A + t • B)) 0 =
        ∑ j ∈ Finset.range (N + 1),
          s ^ j * (if hj : 0 < j then (newtonMatrix (j - 1) A * B).trace else 0) := by
    intro s
    have hu := (hd_lhs s).unique (hd_rhs s)
    rw [hu, adjugate_one_add_smul, Finset.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_range_succ' (f := fun j ↦
      s ^ j * (if hj : 0 < j then (newtonMatrix (j - 1) A * B).trace else 0)) N]
    simp only [lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, pow_succ]
  have heq := eq_of_sum_pow_eq hsum_eq (m + 1) (Nat.succ_lt_succ hm)
  simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at heq
  rw [← heq]
  exact (hpoly (m + 1) (Nat.succ_le_of_lt hm)).hasDerivAt

/-- Trace of the $m$-th Newton matrix: $\mathrm{tr}(T_m(A)) = (N - m) S_m(A)$
for $m \le N$. -/
theorem trace_newtonMatrix {m : ℕ} (hm : m ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    (newtonMatrix m A).trace = ((N - m : ℕ) : ℝ) * elemSymmMatrix m A := by
  induction m with
  | zero =>
    simp [newtonMatrix, Matrix.trace_one]
  | succ m ih =>
    rw [newtonMatrix_succ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, newtonMatrix_comm, trace_newtonMatrix_mul]
    have hcast : ((N - (m + 1) : ℕ) : ℝ) = (N : ℝ) - ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
    rw [hcast]
    ring

/-- Polynomial expansion of $S_k(A + t I)$ in powers of $t$ for $k \le N$:
$S_k(A + t I) = \sum_{j=0}^k \binom{N - j}{k - j} S_j(A) t^{k - j}$. -/
theorem elemSymmMatrix_add_smul_one {k : ℕ} (hkN : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    elemSymmMatrix k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (N - j) (k - j) : ℝ) * elemSymmMatrix j A * t ^ (k - j) := by
  have hdet : ∀ s : ℝ,
      (1 + s • (A + t • (1 : Matrix (Fin N) (Fin N) ℝ))).det =
        ∑ m ∈ Finset.range (N + 1),
          s ^ m * (∑ j ∈ Finset.range (m + 1),
            (Nat.choose (N - j) (m - j) : ℝ) * elemSymmMatrix j A * t ^ (m - j)) := by
    intro s
    let fL : ℝ → ℝ := fun u ↦ (1 + u • (A + t • (1 : Matrix (Fin N) (Fin N) ℝ))).det
    let fR : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.range (N + 1),
      u ^ m * (∑ j ∈ Finset.range (m + 1),
        (Nat.choose (N - j) (m - j) : ℝ) * elemSymmMatrix j A * t ^ (m - j))
    suffices h : fL = fR from congrFun h s
    have hfL : ∀ u, fL u = ∑ m ∈ Finset.range (N + 1),
        u ^ m * elemSymmMatrix m (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      fun u ↦ det_one_add_smul _ u
    have hagree : ∀ u : ℝ, 1 + u * t ≠ 0 → fL u = fR u := by
      intro u hu
      have hmat : (1 : Matrix (Fin N) (Fin N) ℝ) + u • (A + t • 1) =
          (1 + u * t) • (1 + (u / (1 + u * t)) • A) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
        · field_simp [hu]; ring
        · field_simp [hu]
      rw [show fL u = ((1 : Matrix (Fin N) (Fin N) ℝ) + u • (A + t • 1)).det from rfl,
        hmat, Matrix.det_smul, Fintype.card_fin, det_one_add_smul, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (N + 1),
          (1 + u * t) ^ N * ((u / (1 + u * t)) ^ j * elemSymmMatrix j A) =
            ∑ r ∈ Finset.range (N - j + 1),
              u ^ (j + r) * ((Nat.choose (N - j) r : ℝ) * elemSymmMatrix j A * t ^ r) := by
        intro j hj
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : (1 + u * t) ^ N * (u / (1 + u * t)) ^ j =
            (1 + u * t) ^ (N - j) * u ^ j := by
          rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero j hu)]
          have : (1 + u * t) ^ (N - j) * u ^ j * (1 + u * t) ^ j =
              ((1 + u * t) ^ (N - j) * (1 + u * t) ^ j) * u ^ j := by ring
          rw [this, ← pow_add, Nat.sub_add_cancel hjN]
        rw [← mul_assoc, hpow, add_comm (1 : ℝ) (u * t), add_pow]
        simp only [one_pow, mul_one]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_pow, pow_add]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp only [fR, Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ _ p₂ _ h
        simp only [Sigma.mk.inj_iff] at h
        obtain ⟨h1, h2⟩ := h
        have h2' : p₁.1 = p₂.1 := eq_of_heq h2
        exact Sigma.ext h2' (heq_of_eq (by omega))
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · ext <;> simp [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hq.2)]
      · intro p _
        simp only [Nat.add_sub_cancel_left]
    let pL : Polynomial ℝ := ∑ m ∈ Finset.range (N + 1),
      Polynomial.C (elemSymmMatrix m (A + t • 1)) * Polynomial.X ^ m
    let pR : Polynomial ℝ := ∑ m ∈ Finset.range (N + 1),
      Polynomial.C (∑ j ∈ Finset.range (m + 1),
        (Nat.choose (N - j) (m - j) : ℝ) * elemSymmMatrix j A * t ^ (m - j)) * Polynomial.X ^ m
    have hpL : ∀ u, pL.eval u = fL u := fun u ↦ by
      rw [hfL]
      simp only [pL, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    have hpR : ∀ u, pR.eval u = fR u := fun u ↦ by
      simp only [pR, fR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    have hinf : Set.Infinite {u : ℝ | (pL - pR).eval u = 0} := by
      have hsub : {u : ℝ | 1 + u * t ≠ 0} ⊆ {u : ℝ | (pL - pR).eval u = 0} := fun u hu ↦ by
        change (pL - pR).eval u = 0
        rw [Polynomial.eval_sub, hpL u, hpR u, hagree u hu, sub_self]
      refine Set.Infinite.mono hsub ?_
      by_cases ht : t = 0
      · subst ht; simpa using Set.infinite_univ
      · have hcompl : ({u : ℝ | 1 + u * t ≠ 0} : Set ℝ) = Set.univ \ {-t⁻¹} := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
            true_and]
          constructor
          · intro h hu; apply h; rw [hu]; field_simp [ht]; ring
          · intro h hu; apply h; field_simp [ht]; linarith
        rw [hcompl]
        exact Set.infinite_univ.sdiff (Set.finite_singleton _)
    have hzero : pL - pR = 0 := by
      by_contra hne
      have hfin : {u : ℝ | (pL - pR).eval u = 0}.Finite :=
        (pL - pR).roots.toFinset.finite_toSet.subset fun u hu ↦ by
          simpa [Polynomial.mem_roots hne] using hu
      exact hinf hfin
    funext u
    rw [← hpL u, ← hpR u, sub_eq_zero.mp hzero]
  have heq : ∀ s : ℝ,
      ∑ m ∈ Finset.range (N + 1), s ^ m * elemSymmMatrix m (A + t • 1) =
        ∑ m ∈ Finset.range (N + 1), s ^ m *
          (∑ j ∈ Finset.range (m + 1),
            (Nat.choose (N - j) (m - j) : ℝ) * elemSymmMatrix j A * t ^ (m - j)) :=
    fun s ↦ by rw [← det_one_add_smul, hdet s]
  exact eq_of_sum_pow_eq heq k (Nat.lt_succ_of_le hkN)

/-- `elemSymmMatrix k` is homogeneous of degree `k` under real scalar multiplication. -/
theorem elemSymmMatrix_smul (k : ℕ) (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    elemSymmMatrix k (c • A) = c ^ k * elemSymmMatrix k A := by
  by_cases hkN : k ≤ N
  · have hdet : ∀ s : ℝ,
        ∑ m ∈ Finset.range (N + 1), s ^ m * elemSymmMatrix m (c • A) =
          ∑ m ∈ Finset.range (N + 1), s ^ m * (c ^ m * elemSymmMatrix m A) := by
      intro s
      rw [← det_one_add_smul, smul_smul, det_one_add_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow]; ring
    exact eq_of_sum_pow_eq hdet k (Nat.lt_succ_of_le hkN)
  · simp [elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkN)]

/-- `newtonMatrix m` is homogeneous of degree `m`. -/
theorem newtonMatrix_smul (m : ℕ) (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    newtonMatrix m (c • A) = c ^ m • newtonMatrix m A := by
  induction m with
  | zero => simp [newtonMatrix]
  | succ m ih =>
    rw [newtonMatrix_succ, newtonMatrix_succ, elemSymmMatrix_smul, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ', smul_sub, smul_smul]

/-- Continuity of `elemSymmMatrix k`. -/
theorem continuous_elemSymmMatrix (k : ℕ) :
    Continuous (elemSymmMatrix (N := N) k) := by
  by_cases hkN : k ≤ N
  · obtain ⟨w, hw⟩ := exists_vandermonde_weights (N := N) k hkN
    rw [show elemSymmMatrix (N := N) k =
      fun A ↦ ∑ a : Fin (N + 1), w a * (1 + (a : ℝ) • A).det from funext hw]
    have hdet_cont : Continuous (Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ) :=
      Matrix.differentiable_det.continuous
    fun_prop
  · rw [show elemSymmMatrix (N := N) k = fun _ ↦ 0 from
      funext fun A ↦ elemSymmMatrix_of_gt (Nat.lt_of_not_ge hkN) A]
    exact continuous_const

/-- Continuity of `newtonMatrix m`. -/
theorem continuous_newtonMatrix (m : ℕ) :
    Continuous (newtonMatrix (N := N) m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    exact ((continuous_elemSymmMatrix (m + 1)).smul continuous_const).sub
      (continuous_id.mul ih)

end NewtonMatrixAlgebra

/-! ### Piola Divergence-Free Identity for $T_m(D^2 u)$ -/

section PiolaIdentity

variable {N : ℕ}

private lemma fderiv_clm_apply_const_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → (E →L[ℝ] F)} {x : E}
    (hc : DifferentiableAt ℝ c x) (v w : E) :
    fderiv ℝ (fun y ↦ c y v) x w = fderiv ℝ c x w v := by
  have h := fderiv_clm_apply hc (differentiableAt_const v)
  have h1 := congrArg (fun L : E →L[ℝ] F ↦ L w) h
  simpa using h1

/-- Differentiability of each entry `y ↦ euclidHessian u y k l` at a `C³` point `x`. -/
theorem differentiableAt_hessianMatrix_apply {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (k l : Fin N) :
    DifferentiableAt ℝ (fun y ↦ euclidHessian u y k l) x := by
  have heq : (fun y ↦ euclidHessian u y k l) =
      fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single l 1)) y
        (EuclideanSpace.single k 1) := funext fun y ↦ euclidHessian_apply u y k l
  rw [heq]
  have hD : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hD1 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1)) x :=
    hD.clm_apply contDiffAt_const
  have hD2 : ContDiffAt ℝ 1 (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1))) x :=
    hD1.fderiv_right (by norm_num)
  exact (hD2.clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-- Symmetry of third partial derivatives for `euclidHessian u` when `u` is `C³` at `x`. -/
theorem fderiv_hessianMatrix_comm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (j k l : Fin N) :
    fderiv ℝ (fun y ↦ euclidHessian u y k l) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ euclidHessian u y j l) x (EuclideanSpace.single k 1) := by
  have hD : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hD1 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1)) x :=
    hD.clm_apply contDiffAt_const
  have hD2 : ContDiffAt ℝ 1 (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1))) x :=
    hD1.fderiv_right (by norm_num)
  have hsym := hD1.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  have hL : fderiv ℝ (fun y ↦ euclidHessian u y k l) x (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1))) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) := by
    have heq : (fun y ↦ euclidHessian u y k l) =
        fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single l 1)) y
          (EuclideanSpace.single k 1) := funext fun y ↦ euclidHessian_apply u y k l
    rw [heq, fderiv_clm_apply_const_apply (hD2.differentiableAt one_ne_zero)]
  have hR : fderiv ℝ (fun y ↦ euclidHessian u y j l) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1))) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) := by
    have heq : (fun y ↦ euclidHessian u y j l) =
        fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (EuclideanSpace.single l 1)) y
          (EuclideanSpace.single j 1) := funext fun y ↦ euclidHessian_apply u y j l
    rw [heq, fderiv_clm_apply_const_apply (hD2.differentiableAt one_ne_zero)]
  rw [hL, hR, hsym]

/-- Symmetry of the Hessian matrix at a `C²` point. -/
theorem hessianMatrix_isHermitian {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    (euclidHessian u x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.transpose_apply, euclidHessian_apply, euclidHessian_apply]
  have hD : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
    fderiv_clm_apply_const_apply (hD.differentiableAt one_ne_zero) _ _
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fderiv_clm_apply_const_apply (hD.differentiableAt one_ne_zero) _ _
  rw [h1, h2, hu.isSymmSndFDerivAt (by norm_num)]

/-- Differentiability of `y ↦ elemSymmMatrix m (euclidHessian u y)` at a `C³` point. -/
theorem differentiableAt_kHessianOp {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (m : ℕ) :
    DifferentiableAt ℝ (fun y ↦ elemSymmMatrix m (euclidHessian u y)) x := by
  by_cases hm : m ≤ N
  · obtain ⟨w, hw⟩ := exists_vandermonde_weights (N := N) m hm
    rw [show (fun y ↦ elemSymmMatrix m (euclidHessian u y)) =
      fun y ↦ ∑ a : Fin (N + 1), w a * (1 + (a : ℝ) • euclidHessian u y).det from
      funext fun y ↦ hw _]
    refine DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.const_mul ?_ _
    have hH : DifferentiableAt ℝ (fun y ↦ (1 : Matrix (Fin N) (Fin N) ℝ) +
        (a : ℝ) • euclidHessian u y) x := by
      let L : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
        { (Matrix.ofLinearEquiv ℝ).toLinearMap with
          cont := LinearMap.continuous_of_finiteDimensional _ }
      have hdiff_fn : DifferentiableAt ℝ (fun y (k l : Fin N) ↦ euclidHessian u y k l) x :=
        differentiableAt_pi.mpr fun k ↦
          differentiableAt_pi.mpr fun l ↦ differentiableAt_hessianMatrix_apply hu k l
      have hdiff_H : DifferentiableAt ℝ (euclidHessian u) x := L.differentiableAt.comp x hdiff_fn
      exact (differentiableAt_const _).add (hdiff_H.const_smul (a : ℝ))
    exact (Matrix.differentiable_det _).comp x hH
  · rw [show (fun y ↦ elemSymmMatrix m (euclidHessian u y)) = fun _ ↦ 0 from
      funext fun _ ↦ elemSymmMatrix_of_gt (Nat.lt_of_not_ge hm) _]
    exact differentiableAt_const 0

/-- Differentiability of `y ↦ newtonMatrix m (euclidHessian u y) i j` at a `C³` point. -/
theorem differentiableAt_newtonMatrix_hessianMatrix {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (m : ℕ) (i j : Fin N) :
    DifferentiableAt ℝ (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x := by
  induction m generalizing i j with
  | zero => exact differentiableAt_const _
  | succ m ih =>
    simp only [newtonMatrix_succ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply]
    exact ((differentiableAt_kHessianOp hu (m + 1)).mul (differentiableAt_const _)).sub
      (DifferentiableAt.fun_sum fun l _ ↦
        (differentiableAt_hessianMatrix_apply hu i l).mul (ih l j))

/-- **Piola Divergence-Free Identity for $T_m(D^2 u)$**: for any `C³` function $u$ at $x$,
every row and column of $T_m(D^2 u)$ is divergence-free:
$\sum_i \partial_i (T_m(D^2 u))_{ij}(x) = 0$. -/
theorem sum_fderiv_newtonMatrix_hessianMatrix_eq_zero {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 3 u x) (m : ℕ) (j : Fin N) :
    ∑ i : Fin N, fderiv ℝ (fun y ↦ newtonMatrix m (euclidHessian u y) i j) x
      (EuclideanSpace.single i 1) = 0 := by
  by_cases hm : m < N
  · have hpiola : ∀ s : ℝ,
        ∑ i : Fin N, fderiv ℝ (fun y ↦ (1 + s • euclidHessian u y).adjugate j i) x
          (EuclideanSpace.single i 1) = 0 := by
      intro s
      refine Matrix.sum_fderiv_adjugate_eq_zero_of_comm
        (fun y ↦ (1 : Matrix (Fin N) (Fin N) ℝ) + s • euclidHessian u y)
        (fun i ↦ EuclideanSpace.single i 1) x ?_ ?_ j
      · intro k l
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact (differentiableAt_const _).add
          ((differentiableAt_hessianMatrix_apply hu k l).const_mul s)
      · intro a k l
        have h1 : fderiv ℝ (fun y ↦ (1 : Matrix (Fin N) (Fin N) ℝ) k l +
            s * euclidHessian u y k l) x (EuclideanSpace.single a 1) =
            s * fderiv ℝ (fun y ↦ euclidHessian u y k l) x (EuclideanSpace.single a 1) := by
          rw [fderiv_const_add, fderiv_const_mul (differentiableAt_hessianMatrix_apply hu k l)]
          rfl
        have h2 : fderiv ℝ (fun y ↦ (1 : Matrix (Fin N) (Fin N) ℝ) a l +
            s * euclidHessian u y a l) x (EuclideanSpace.single k 1) =
            s * fderiv ℝ (fun y ↦ euclidHessian u y a l) x (EuclideanSpace.single k 1) := by
          rw [fderiv_const_add, fderiv_const_mul (differentiableAt_hessianMatrix_apply hu a l)]
          rfl
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rw [h1, h2, fderiv_hessianMatrix_comm hu a k l]
    have hsym : ∀ i : Fin N, ∀ s : ℝ,
        (fun y ↦ (1 + s • euclidHessian u y).adjugate j i) =ᶠ[𝓝 x]
          fun y ↦ (1 + s • euclidHessian u y).adjugate i j := by
      intro i s
      filter_upwards [hu.eventually (by norm_num)] with y hy
      have hH : (euclidHessian u y).IsHermitian :=
        hessianMatrix_isHermitian (hy.of_le (by norm_num))
      have hsymM : ((1 : Matrix (Fin N) (Fin N) ℝ) + s • euclidHessian u y).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
        rw [hH]
      exact congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) hsymM.adjugate
    have hsum : ∀ s : ℝ,
        ∑ r ∈ Finset.range N, s ^ r *
          (∑ i : Fin N, fderiv ℝ (fun y ↦ newtonMatrix r (euclidHessian u y) i j) x
            (EuclideanSpace.single i 1)) =
        ∑ r ∈ Finset.range N, s ^ r * (0 : ℝ) := by
      intro s
      simp only [mul_zero, Finset.sum_const_zero]
      have h0 := hpiola s
      have h1 : ∀ i : Fin N,
          fderiv ℝ (fun y ↦ (1 + s • euclidHessian u y).adjugate j i) x
            (EuclideanSpace.single i 1) =
          ∑ r ∈ Finset.range N, s ^ r *
            fderiv ℝ (fun y ↦ newtonMatrix r (euclidHessian u y) i j) x
              (EuclideanSpace.single i 1) := by
        intro i
        rw [(hsym i s).fderiv_eq]
        have heq : (fun y ↦ (1 + s • euclidHessian u y).adjugate i j) =
            fun y ↦ ∑ r ∈ Finset.range N, s ^ r * newtonMatrix r (euclidHessian u y) i j := by
          funext y; simp [adjugate_one_add_smul, Matrix.sum_apply]
        rw [heq, fderiv_fun_sum fun r _ ↦
          (differentiableAt_newtonMatrix_hessianMatrix hu r i j).const_mul (s ^ r)]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [fderiv_const_mul (differentiableAt_newtonMatrix_hessianMatrix hu r i j)]
        rfl
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm] at h0
      simpa [Finset.mul_sum] using h0
    exact eq_of_sum_pow_eq hsum m hm
  · have hmN : N ≤ m := Nat.le_of_not_lt hm
    have hT : ∀ r, N ≤ r → ∀ y, newtonMatrix r (euclidHessian u y) = 0 := by
      intro r
      induction r with
      | zero =>
        intro hN0 y
        have hN0' : N = 0 := Nat.eq_zero_of_le_zero hN0
        subst hN0'; exact Subsingleton.elim _ _
      | succ r ih =>
        intro hr y
        by_cases hEq : r + 1 = N
        · rw [hEq]; exact newtonMatrix_self _
        · rw [newtonMatrix_succ, elemSymmMatrix_of_gt (by omega), zero_smul, zero_sub,
            ih (by omega) y, Matrix.mul_zero, neg_zero]
    simp [hT m hmN]

end PiolaIdentity

/-! ### Open Gårding Cone, Real-Rootedness, and Gårding's Hyperbolicity Theorem -/

section GardingConeDuality

variable {N : ℕ}

/-- Open Gårding $k$-admissibility cone $\Gamma_k$: symmetric matrices $A$ with
$S_j(A) > 0$ for all $1 \le j \le k$. -/
@[expose] def IsStrictKAdmissibleMatrix (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j A

/-- Definitional characterization of the open Gårding cone $\Gamma_k$. -/
@[grind =]
theorem isStrictKAdmissibleMatrix_iff (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    IsStrictKAdmissibleMatrix k A ↔
      A.IsHermitian ∧ ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j A := Iff.rfl

/-- Every strictly $k$-admissible matrix in $\Gamma_k$ lies in the closed Gårding cone
$\overline{\Gamma}_k$. -/
theorem IsStrictKAdmissibleMatrix.isKAdmissible {k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (h : IsStrictKAdmissibleMatrix k A) : IsKAdmissibleMatrix k A :=
  (isKAdmissibleMatrix_iff k A).mpr ⟨h.1, fun j hj1 hjk ↦ (h.2 j hj1 hjk).le⟩

/-- For $k \le N$, the identity matrix $I_N$ belongs to the open Gårding cone $\Gamma_k$. -/
theorem isStrictKAdmissibleMatrix_one_matrix {k : ℕ} (hkN : k ≤ N) :
    IsStrictKAdmissibleMatrix k (1 : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨Matrix.isHermitian_one, fun j _ hjk ↦ by
    rw [elemSymmMatrix_one_matrix]
    exact Nat.cast_pos.mpr (Nat.choose_pos (hjk.trans hkN))⟩

/-- For $k \ge 1$, the zero matrix does not belong to the open Gårding cone $\Gamma_k$. -/
theorem not_isStrictKAdmissibleMatrix_zero {k : ℕ} (hk1 : 1 ≤ k) :
    ¬ IsStrictKAdmissibleMatrix k (0 : Matrix (Fin N) (Fin N) ℝ) := by
  intro h
  have hpos := h.2 k hk1 le_rfl
  rw [elemSymmMatrix_zero_matrix hk1] at hpos
  exact lt_irrefl 0 hpos

/-- Real polynomial $p_{k, A}(t) = S_k(A + t I)$ as an element of `ℝ[X]`. -/
noncomputable def shiftSymmPoly (k : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((Nat.choose (N - j) (k - j) : ℝ) * elemSymmMatrix j A) *
      Polynomial.X ^ (k - j)

/-- For $k \le N$, evaluating `shiftSymmPoly k A` at $t \in \mathbb{R}$ recovers
$S_k(A + t I_N)$. -/
theorem eval_shiftSymmPoly {k : ℕ} (hkN : k ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    (shiftSymmPoly k A).eval t = elemSymmMatrix k (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  rw [elemSymmMatrix_add_smul_one hkN]
  simp only [shiftSymmPoly, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- For $r \le k$, the $r$-th coefficient of `shiftSymmPoly k A` is
$\binom{N - (k - r)}{r} S_{k - r}(A)$. -/
theorem coeff_shiftSymmPoly {k : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {r : ℕ} (hr : r ≤ k) :
    (shiftSymmPoly k A).coeff r =
      (Nat.choose (N - (k - r)) r : ℝ) * elemSymmMatrix (k - r) A := by
  simp only [shiftSymmPoly, finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (k - r)]
  · simp [Nat.sub_sub_self hr]
  · intro j hj hne
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne' : r ≠ k - j := by omega
    simp [hne']
  · intro hmem
    exfalso; exact hmem (Finset.mem_range.mpr (by omega))

/-- For $k \le N$, the shift polynomial `shiftSymmPoly k A` has degree $k$. -/
theorem natDegree_shiftSymmPoly {k : ℕ} (hkN : k ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    (shiftSymmPoly k A).natDegree = k := by
  have hle : (shiftSymmPoly k A).natDegree ≤ k := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le k j)
  have hlead : (shiftSymmPoly k A).coeff k ≠ 0 := by
    rw [coeff_shiftSymmPoly A le_rfl, Nat.sub_self, Nat.sub_zero, elemSymmMatrix_zero, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlead)

/-- For $k \le N$, the leading coefficient of `shiftSymmPoly k A` is $\binom{N}{k}$. -/
theorem leadingCoeff_shiftSymmPoly {k : ℕ} (hkN : k ≤ N) (A : Matrix (Fin N) (Fin N) ℝ) :
    (shiftSymmPoly k A).leadingCoeff = (Nat.choose N k : ℝ) := by
  rw [Polynomial.leadingCoeff, natDegree_shiftSymmPoly hkN, coeff_shiftSymmPoly A le_rfl,
    Nat.sub_self, Nat.sub_zero, elemSymmMatrix_zero, mul_one]

/-- For $1 \le k \le N$, differentiating `shiftSymmPoly k A` lowers the index:
$p_{k, A}' = (N - k + 1)\, p_{k - 1, A}$. -/
theorem derivative_shiftSymmPoly {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    (A : Matrix (Fin N) (Fin N) ℝ) :
    (shiftSymmPoly k A).derivative =
      Polynomial.C ((N - k + 1 : ℕ) : ℝ) * shiftSymmPoly (k - 1) A := by
  apply Polynomial.funext
  intro t
  have hd1 : HasDerivAt (fun s : ℝ ↦ (shiftSymmPoly k A).eval s)
      ((shiftSymmPoly k A).derivative.eval t) t := (shiftSymmPoly k A).hasDerivAt t
  have hd2 : HasDerivAt (fun s : ℝ ↦ (shiftSymmPoly k A).eval s)
      (((N - (k - 1) : ℕ) : ℝ) * elemSymmMatrix (k - 1) (A + t • 1)) t := by
    rw [show (fun s : ℝ ↦ (shiftSymmPoly k A).eval s) =
      fun s : ℝ ↦ elemSymmMatrix k ((A + t • 1) + (s - t) • (1 : Matrix (Fin N) (Fin N) ℝ)) from by
      funext s
      rw [eval_shiftSymmPoly hkN, add_assoc, ← add_smul, add_sub_cancel]]
    have h0 := hasDerivAt_elemSymmMatrix_add_smul (k - 1) (by omega) (A + t • 1) 1
    rw [Nat.sub_add_cancel hk, Matrix.mul_one, trace_newtonMatrix (by omega)] at h0
    have hsub_deriv : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hcomp := (h0.comp_of_eq t hsub_deriv (sub_self t).symm).congr_deriv (mul_one _)
    exact hcomp
  have hu := hd1.unique hd2
  rw [hu, Polynomial.eval_mul, Polynomial.eval_C, eval_shiftSymmPoly (by omega)]
  have hN : N - (k - 1) = N - k + 1 := by omega
  rw [hN]

/-- Rolle's theorem for splitting of real polynomials: if `p : ℝ[X]` has
`p.roots.card = p.natDegree`, then its derivative also has
`p.derivative.roots.card = p.derivative.natDegree`. -/
private lemma card_roots_derivative_eq_natDegree {p : Polynomial ℝ}
    (hp : p.roots.card = p.natDegree) (hdeg : 1 ≤ p.natDegree) :
    p.derivative.roots.card = p.derivative.natDegree := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hder_deg : p.derivative.natDegree = p.natDegree - 1 := by
    have hne : p.leadingCoeff * (p.natDegree : ℝ) ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (Nat.cast_ne_zero.mpr (by omega))
    have h1 : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg, ← Polynomial.leadingCoeff]
      have hcast : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hdeg
      rw [hcast]
      exact hne
    exact le_antisymm (Polynomial.natDegree_derivative_le p)
      (Polynomial.le_natDegree_of_ne_zero h1)
  have hle : p.derivative.roots.card ≤ p.derivative.natDegree := Polynomial.card_roots' _
  have hge := Polynomial.card_roots_le_derivative p
  omega

/-- For $k \le N$, every Hermitian matrix $A$ makes $p_{k, A}(t) = S_k(A + t I)$ real-rooted:
`card (shiftSymmPoly k A).roots = k`. -/
theorem card_roots_shiftSymmPoly {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    (shiftSymmPoly k A).roots.card = k := by
  suffices h : ∀ d ≤ N, (shiftSymmPoly (N - d) A).roots.card = N - d by
    have := h (N - k) (Nat.sub_le N k)
    rwa [Nat.sub_sub_self hkN] at this
  intro d hd
  induction d with
  | zero =>
    rw [Nat.sub_zero]
    have hprod : shiftSymmPoly N A =
        ∏ i : Fin N, (Polynomial.X + Polynomial.C (hA.eigenvalues i)) := by
      apply Polynomial.funext
      intro t
      rw [eval_shiftSymmPoly le_rfl, elemSymmMatrix_self]
      have hchar : (A + t • (1 : Matrix (Fin N) (Fin N) ℝ)).det =
          (-1 : ℝ) ^ N * A.charpoly.eval (-t) := by
        have h1 : A + t • (1 : Matrix (Fin N) (Fin N) ℝ) =
            (-1 : ℝ) • (Matrix.scalar (Fin N) (-t) - A) := by
          ext i j
          by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
        rw [h1, Matrix.det_smul, Fintype.card_fin, ← Matrix.eval_charpoly]
      rw [hchar, hA.charpoly_eq, Polynomial.eval_prod, Polynomial.eval_prod]
      rw [show (-1 : ℝ) ^ N = ∏ _ : Fin N, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        RCLike.ofReal_real_eq_id, id_eq]
      ring
    rw [hprod]
    have hne : (∏ i : Fin N, (Polynomial.X + Polynomial.C (hA.eigenvalues i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rw [show Polynomial.X + Polynomial.C (hA.eigenvalues i) =
          Polynomial.X - Polynomial.C (-hA.eigenvalues i) by simp [sub_neg_eq_add]]
        exact Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_prod (fun i : Fin N ↦ Polynomial.X + Polynomial.C (hA.eigenvalues i))
      Finset.univ hne]
    simp only [Multiset.card_bind]
    have h1 : ∀ i : Fin N,
        (Polynomial.X + Polynomial.C (hA.eigenvalues i)).roots.card = 1 := fun i ↦ by
      rw [show Polynomial.X + Polynomial.C (hA.eigenvalues i) =
        Polynomial.X - Polynomial.C (-hA.eigenvalues i) by simp [sub_neg_eq_add],
        Polynomial.roots_X_sub_C]
      simp
    simp only [Finset.sum_map_val, Function.comp_apply, h1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  | succ d ih =>
    have hd' : d ≤ N := by omega
    have hdeg1 : 1 ≤ (shiftSymmPoly (N - d) A).natDegree := by
      rw [natDegree_shiftSymmPoly (Nat.sub_le N d)]; omega
    have hcard := card_roots_derivative_eq_natDegree (by
      rw [natDegree_shiftSymmPoly (Nat.sub_le N d)]; exact ih hd') hdeg1
    rw [derivative_shiftSymmPoly (by omega) (Nat.sub_le N d)] at hcard
    have hc0 : ((N - (N - d) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Polynomial.roots_C_mul _ hc0, Polynomial.natDegree_C_mul hc0] at hcard
    rw [natDegree_shiftSymmPoly (by omega)] at hcard
    have hsub : N - d - 1 = N - (d + 1) := by omega
    rwa [hsub] at hcard

/-- Factorization of `shiftSymmPoly k A` over its real roots for Hermitian `A` and $k \le N$. -/
theorem shiftSymmPoly_eq_C_mul_prod_roots {k : ℕ} (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    shiftSymmPoly k A =
      Polynomial.C (Nat.choose N k : ℝ) *
        ((shiftSymmPoly k A).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  have hcard : (shiftSymmPoly k A).roots.card = (shiftSymmPoly k A).natDegree := by
    rw [card_roots_shiftSymmPoly hkN hA, natDegree_shiftSymmPoly hkN]
  have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [leadingCoeff_shiftSymmPoly hkN] at h
  exact h.symm

/-- Root characterization of the open Gårding cone $\Gamma_k$ ($1 \le k \le N$): for a Hermitian
matrix $A$, $A \in \Gamma_k \iff$ all roots of $S_k(A + t I)$ are strictly negative. -/
theorem isStrictKAdmissibleMatrix_iff_roots_neg {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    IsStrictKAdmissibleMatrix k A ↔ ∀ r ∈ (shiftSymmPoly k A).roots, r < 0 := by
  constructor
  · intro h r hr
    by_contra hge
    push Not at hge
    have hp0 : shiftSymmPoly k A ≠ 0 := by
      intro h0
      have := natDegree_shiftSymmPoly hkN A
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hev : (shiftSymmPoly k A).eval r = 0 := (Polynomial.mem_roots hp0).mp hr
    rw [eval_shiftSymmPoly hkN, elemSymmMatrix_add_smul_one hkN] at hev
    have hpos : 0 < ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (N - j) (k - j) : ℝ) * elemSymmMatrix j A * r ^ (k - j) := by
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
      · have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hSj : 0 ≤ elemSymmMatrix j A := by
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · simp
          · exact (h.2 j hj1 hjk).le
        positivity
      · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul]
        exact h.2 k hk1 le_rfl
    linarith
  · intro hneg
    refine ⟨hA, fun j hj1 hjk ↦ ?_⟩
    have hfac := shiftSymmPoly_eq_C_mul_prod_roots hkN hA
    have hpos_coeff : ∀ (s : Multiset ℝ), (∀ r ∈ s, r < 0) →
        ∀ d ≤ s.card, 0 < ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff d := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _ d hd
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (by simpa using hd)
        subst hd0; simp
      | cons a s ih =>
        intro hs d hd
        have ha : a < 0 := hs a (Multiset.mem_cons_self a s)
        have hs' : ∀ r ∈ s, r < 0 := fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul]
        rcases d with _ | d
        · rw [Polynomial.coeff_X_mul_zero, zero_sub]
          have h0 := ih hs' 0 (Nat.zero_le _)
          nlinarith
        · rw [Polynomial.coeff_X_mul]
          have h1 := ih hs' d (by simpa using hd)
          have h2 : 0 ≤ ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).coeff (d + 1) := by
            by_cases hds : d + 1 ≤ s.card
            · exact (ih hs' (d + 1) hds).le
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
              have hdeg :
                  ((s.map fun r ↦ Polynomial.X - Polynomial.C r).prod).natDegree ≤ s.card := by
                have := Polynomial.natDegree_multiset_prod_le
                  (s.map fun r ↦ Polynomial.X - Polynomial.C r)
                have hsum :
                    ((s.map fun r ↦ Polynomial.X - Polynomial.C r).map Polynomial.natDegree).sum =
                      s.card := by
                  rw [Multiset.map_map]
                  have : (Polynomial.natDegree ∘ fun r : ℝ ↦ Polynomial.X - Polynomial.C r) =
                      fun _ ↦ 1 := funext fun r ↦ Polynomial.natDegree_X_sub_C r
                  rw [this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
                omega
              omega
          nlinarith
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff (k - j)) hfac
    rw [coeff_shiftSymmPoly A (Nat.sub_le k j), Nat.sub_sub_self hjk,
      Polynomial.coeff_C_mul] at hc
    have hpos := hpos_coeff _ hneg (k - j)
      (by rw [card_roots_shiftSymmPoly hkN hA]; exact Nat.sub_le k j)
    have hchN : (0 : ℝ) < (Nat.choose N k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
    have hchJ : (0 : ℝ) < (Nat.choose (N - j) (k - j) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hprod_pos : 0 < (Nat.choose (N - j) (k - j) : ℝ) * elemSymmMatrix j A := by
      rw [hc]; exact mul_pos hchN hpos
    exact pos_of_mul_pos_right hprod_pos hchJ.le

/-- Root characterization of the closed Gårding cone $\overline{\Gamma}_k$ ($1 \le k \le N$):
for a Hermitian matrix $A$, $A \in \overline{\Gamma}_k \iff$ all roots of $S_k(A + t I)$ are
$\le 0$. -/
theorem isKAdmissibleMatrix_iff_roots_nonpos {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    IsKAdmissibleMatrix k A ↔ ∀ r ∈ (shiftSymmPoly k A).roots, r ≤ 0 := by
  constructor
  · intro h r hr
    have h' := (isKAdmissibleMatrix_iff k A).mp h
    by_contra hgt
    push Not at hgt
    have hp0 : shiftSymmPoly k A ≠ 0 := by
      intro h0
      have := natDegree_shiftSymmPoly hkN A
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hev : (shiftSymmPoly k A).eval r = 0 := (Polynomial.mem_roots hp0).mp hr
    rw [eval_shiftSymmPoly hkN, elemSymmMatrix_add_smul_one hkN] at hev
    have hpos : 0 < ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (N - j) (k - j) : ℝ) * elemSymmMatrix j A * r ^ (k - j) := by
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
      · have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hSj : 0 ≤ elemSymmMatrix j A := by
          rcases Nat.eq_zero_or_pos j with rfl | hj1
          · simp
          · exact h'.2 j hj1 hjk
        positivity
      · rw [Nat.sub_zero, Nat.sub_zero, elemSymmMatrix_zero, mul_one]
        exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) (pow_pos hgt k)
    linarith
  · intro hnonpos
    rw [isKAdmissibleMatrix_iff]
    refine ⟨hA, fun j hj1 hjk ↦ ?_⟩
    have hstrict : ∀ δ : ℝ, 0 < δ → IsStrictKAdmissibleMatrix k (A + δ • 1) := by
      intro δ hδ
      have hAδ : (A + δ • 1).IsHermitian :=
        hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all δ))
      rw [isStrictKAdmissibleMatrix_iff_roots_neg hk1 hkN hAδ]
      intro r hr
      have hpδ0 : shiftSymmPoly k (A + δ • 1) ≠ 0 := by
        intro h0
        have := natDegree_shiftSymmPoly hkN (A + δ • 1)
        rw [h0, Polynomial.natDegree_zero] at this
        omega
      have hp0 : shiftSymmPoly k A ≠ 0 := by
        intro h0
        have := natDegree_shiftSymmPoly hkN A
        rw [h0, Polynomial.natDegree_zero] at this
        omega
      have hev : (shiftSymmPoly k A).eval (r + δ) = 0 := by
        have hr0 : (shiftSymmPoly k (A + δ • 1)).eval r = 0 := (Polynomial.mem_roots hpδ0).mp hr
        rw [eval_shiftSymmPoly hkN] at hr0 ⊢
        simpa [add_assoc, add_smul, add_comm] using hr0
      have hmem : r + δ ∈ (shiftSymmPoly k A).roots := (Polynomial.mem_roots hp0).mpr hev
      linarith [hnonpos (r + δ) hmem]
    have htend : Tendsto (fun δ : ℝ ↦ elemSymmMatrix j (A + δ • (1 : Matrix (Fin N) (Fin N) ℝ)))
        (𝓝[>] 0) (𝓝 (elemSymmMatrix j A)) := by
      have hcont :
          Continuous fun δ : ℝ ↦ elemSymmMatrix j (A + δ • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
        (continuous_elemSymmMatrix j).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have h0 := (hcont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_smul, add_zero] using h0
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦
      (hstrict δ hδ).2 j hj1 hjk |>.le)

/-- Shifting a matrix $A \in \overline{\Gamma}_k$ ($1 \le k \le N$) by any positive scalar
multiple $\delta I_N$ ($\delta > 0$) places $A + \delta I_N$ in the open Gårding cone
$\Gamma_k$. -/
theorem IsKAdmissibleMatrix.add_pos_smul_one {k : ℕ} (_hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) {δ : ℝ} (hδ : 0 < δ) :
    IsStrictKAdmissibleMatrix k (A + δ • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have hA' := (isKAdmissibleMatrix_iff k A).mp hA
  refine ⟨hA'.1.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all δ)), fun j hj1 hjk ↦ ?_⟩
  rw [elemSymmMatrix_add_smul_one (hjk.trans hkN)]
  refine Finset.sum_pos' (fun r hr ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j), ?_⟩
  · have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hSr : 0 ≤ elemSymmMatrix r A := by
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · simp
      · exact hA'.2 r hr1 (hrj.trans hjk)
    positivity
  · rw [Nat.sub_zero, Nat.sub_zero, elemSymmMatrix_zero, mul_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (hjk.trans hkN))) (pow_pos hδ j)

/-- If $1 \le k \le N$ and $A$ is Hermitian with $A \notin \overline{\Gamma}_k$, there exists
$t_* > 0$ such that $A + t_* I_N \in \overline{\Gamma}_k$, $S_k(A + t_* I_N) = 0$, and every
real root $r$ of `shiftSymmPoly k A` satisfies $r \le t_*$. -/
theorem exists_shift_on_boundary_of_not_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hnot : ¬ IsKAdmissibleMatrix k A) :
    ∃ tstar > 0, IsKAdmissibleMatrix k (A + tstar • 1) ∧
      elemSymmMatrix k (A + tstar • 1) = 0 ∧
      ∀ r ∈ (shiftSymmPoly k A).roots, r ≤ tstar := by
  have hne : (shiftSymmPoly k A).roots.toFinset.Nonempty := by
    have hcard := card_roots_shiftSymmPoly hkN hA
    obtain ⟨r, hr⟩ :=
      Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (shiftSymmPoly k A).roots.card)
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  let tstar := (shiftSymmPoly k A).roots.toFinset.max' hne
  have htmem : tstar ∈ (shiftSymmPoly k A).roots :=
    Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
  have htle : ∀ r ∈ (shiftSymmPoly k A).roots, r ≤ tstar := fun r hr ↦
    Finset.le_max' _ r (Multiset.mem_toFinset.mpr hr)
  have htpos : 0 < tstar := by
    by_contra hle
    push Not at hle
    exact hnot ((isKAdmissibleMatrix_iff_roots_nonpos hk1 hkN hA).mpr fun r hr ↦
      (htle r hr).trans hle)
  have hp0 : shiftSymmPoly k A ≠ 0 := by
    intro h0
    have := natDegree_shiftSymmPoly hkN A
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  have h0 : elemSymmMatrix k (A + tstar • 1) = 0 := by
    rw [← eval_shiftSymmPoly hkN]
    exact (Polynomial.mem_roots hp0).mp htmem
  have hAt : (A + tstar • 1).IsHermitian :=
    hA.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all tstar))
  have hadm : IsKAdmissibleMatrix k (A + tstar • 1) := by
    rw [isKAdmissibleMatrix_iff_roots_nonpos hk1 hkN hAt]
    intro r hr
    have hpt0 : shiftSymmPoly k (A + tstar • 1) ≠ 0 := by
      intro h0'
      have := natDegree_shiftSymmPoly hkN (A + tstar • 1)
      rw [h0', Polynomial.natDegree_zero] at this
      omega
    have hev : (shiftSymmPoly k A).eval (r + tstar) = 0 := by
      have hr0 : (shiftSymmPoly k (A + tstar • 1)).eval r = 0 :=
        (Polynomial.mem_roots hpt0).mp hr
      rw [eval_shiftSymmPoly hkN] at hr0 ⊢
      have hmat : A + (r + tstar) • (1 : Matrix (Fin N) (Fin N) ℝ) =
          (A + tstar • 1) + r • 1 := by
        rw [add_smul, add_comm (r • _), ← add_assoc]
      rwa [hmat]
    have hmem : r + tstar ∈ (shiftSymmPoly k A).roots := (Polynomial.mem_roots hp0).mpr hev
    linarith [htle (r + tstar) hmem]
  exact ⟨tstar, htpos, hadm, h0, htle⟩

/-- Uniqueness of the positive boundary shift into $\overline{\Gamma}_k$ ($1 \le k \le N$):
for any Hermitian matrix $A \notin \overline{\Gamma}_k$, there exists a unique $t_* > 0$ such
that $A + t_* I_N \in \overline{\Gamma}_k$ and $S_k(A + t_* I_N) = 0$. -/
theorem existsUnique_shift_on_boundary_of_not_isKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hnot : ¬ IsKAdmissibleMatrix k A) :
    ∃! tstar : ℝ, 0 < tstar ∧ IsKAdmissibleMatrix k (A + tstar • 1) ∧
      elemSymmMatrix k (A + tstar • 1) = 0 := by
  obtain ⟨tstar, htpos, hadm, h0, _⟩ :=
    exists_shift_on_boundary_of_not_isKAdmissible hk1 hkN hA hnot
  refine ⟨tstar, ⟨htpos, hadm, h0⟩, fun t ⟨_, ht_adm, ht0⟩ ↦ ?_⟩
  rcases lt_trichotomy t tstar with hlt | rfl | hgt
  · have hstrict := ht_adm.add_pos_smul_one hk1 hkN (sub_pos.mpr hlt)
    have heq : A + t • (1 : Matrix (Fin N) (Fin N) ℝ) + (tstar - t) • 1 = A + tstar • 1 := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [heq] at hstrict
    exact absurd h0 (hstrict.2 k hk1 le_rfl).ne'
  · rfl
  · have hstrict := hadm.add_pos_smul_one hk1 hkN (sub_pos.mpr hgt)
    have heq : A + tstar • (1 : Matrix (Fin N) (Fin N) ℝ) + (t - tstar) • 1 = A + t • 1 := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    rw [heq] at hstrict
    exact absurd ht0 (hstrict.2 k hk1 le_rfl).ne'

/-- The open Gårding cone $\Gamma_k$ ($1 \le k \le N$) is path-connected to $I_N$: for every
$B \in \Gamma_k$, there is a continuous path `γ : ℝ → Matrix (Fin N) (Fin N) ℝ` with `γ 0 = 1`,
`γ 1 = B`, and `γ s ∈ Γ_k` for all `s ∈ [0, 1]`. -/
theorem exists_path_in_strictKAdmissible {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : IsStrictKAdmissibleMatrix k B) :
    ∃ γ : ℝ → Matrix (Fin N) (Fin N) ℝ, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = B ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, IsStrictKAdmissibleMatrix k (γ s) := by
  have hopen : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ j ∈ Finset.Icc 1 k, 0 < elemSymmMatrix j ((1 : Matrix (Fin N) (Fin N) ℝ) + ε • B) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hcont :
        Continuous fun ε : ℝ ↦ elemSymmMatrix j ((1 : Matrix (Fin N) (Fin N) ℝ) + ε • B) :=
      (continuous_elemSymmMatrix j).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : 0 < elemSymmMatrix j ((1 : Matrix (Fin N) (Fin N) ℝ) + (0 : ℝ) • B) := by
      rw [zero_smul, add_zero, elemSymmMatrix_one_matrix]
      exact Nat.cast_pos.mpr (Nat.choose_pos ((Finset.mem_Icc.mp hj).2.trans hkN))
    exact hcont.continuousAt.eventually (Ioi_mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen
  let R : ℝ := 2 / δ
  have hR : 0 < R := by positivity
  let seg1 (s : ℝ) : Matrix (Fin N) (Fin N) ℝ := 1 + (3 * s / R) • B
  let seg2 (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    ((1 - (3 * s - 1)) + (3 * s - 1) * R) • (1 + R⁻¹ • B)
  let seg3 (s : ℝ) : Matrix (Fin N) (Fin N) ℝ := B + ((3 - 3 * s) * R) • 1
  let γ (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    if s ≤ 1 / 3 then seg1 s else if s ≤ 2 / 3 then seg2 s else seg3 s
  have hjoin1 : seg1 (1 / 3) = seg2 (1 / 3) := by
    simp only [seg1, seg2]
    norm_num
  have hjoin2 : seg2 (2 / 3) = seg3 (2 / 3) := by
    simp only [seg2, seg3]
    have h1 : (1 - (3 * (2 / 3 : ℝ) - 1)) + (3 * (2 / 3 : ℝ) - 1) * R = R := by ring
    have h2 : (3 - 3 * (2 / 3 : ℝ)) * R = R := by ring
    rw [h1, h2, smul_add, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_comm]
  have hcont : Continuous γ := by
    have hc1 : Continuous seg1 := by unfold seg1; fun_prop
    have hc2 : Continuous seg2 := by unfold seg2; fun_prop
    have hc3 : Continuous seg3 := by unfold seg3; fun_prop
    have hc23 : Continuous fun s ↦ if s ≤ 2 / 3 then seg2 s else seg3 s :=
      Continuous.if_le hc2 hc3 continuous_id continuous_const fun s hs ↦ by rw [hs, hjoin2]
    exact Continuous.if_le hc1 hc23 continuous_id continuous_const fun s hs ↦ by
      rw [hs, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) h), hjoin1]
  refine ⟨γ, hcont, ?_, ?_, ?_⟩
  · simp [γ, seg1]
  · simp only [γ, show ¬ ((1 : ℝ) ≤ 1 / 3) by norm_num, show ¬ ((1 : ℝ) ≤ 2 / 3) by norm_num,
      ↓reduceIte, seg3]
    norm_num
  · intro s hs
    simp only [γ]
    split_ifs with h1 h2
    · refine ⟨Matrix.isHermitian_one.add (hB.1.smul (IsSelfAdjoint.all _)), fun j hj1 hjk ↦ ?_⟩
      have hdist : dist (3 * s / R) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hs.1; positivity)]
        have : 3 * s / R ≤ 1 / R := by
          have : 3 * s ≤ 1 := by linarith
          exact div_le_div_of_nonneg_right this hR.le
        have h1R : 1 / R = δ / 2 := by simp [R]
        linarith
      exact hball hdist j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
    · have hcpos : 0 < (1 - (3 * s - 1)) + (3 * s - 1) * R := by
        have ht0 : 0 ≤ 3 * s - 1 := by linarith
        have ht1 : 3 * s - 1 ≤ 1 := by linarith
        nlinarith
      have hbase : IsStrictKAdmissibleMatrix k (1 + R⁻¹ • B) := by
        refine ⟨Matrix.isHermitian_one.add (hB.1.smul (IsSelfAdjoint.all _)), fun j hj1 hjk ↦ ?_⟩
        have hdist : dist R⁻¹ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hR)]
          have : R⁻¹ = δ / 2 := by simp [R]
          linarith
        exact hball hdist j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
      refine ⟨hbase.1.smul (IsSelfAdjoint.all _), fun j hj1 hjk ↦ ?_⟩
      rw [elemSymmMatrix_smul]
      exact mul_pos (pow_pos hcpos j) (hbase.2 j hj1 hjk)
    · have ht0 : 0 ≤ (3 - 3 * s) * R := by
        have : 0 ≤ 3 - 3 * s := by linarith [hs.2]
        exact mul_nonneg this hR.le
      rcases eq_or_lt_of_le ht0 with heq | hpos
      · simp only [seg3, ← heq, zero_smul, add_zero]; exact hB
      · exact hB.isKAdmissible.add_pos_smul_one hk1 hkN hpos

end GardingConeDuality

end TauCeti.PDE
