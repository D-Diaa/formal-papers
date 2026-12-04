/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.BlockTriangularHurwitz
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Real Schur Block Decomposition, Blinn Planar Parameterization, and Planar Rational Lyapunov Form

This module establishes the full orthogonal real Schur block-triangular decomposition (Horn and
Johnson, *Matrix Analysis*, Theorem 2.3.4) over `Matrix (Fin n) (Fin n) ℝ`, the planar
symmetric–antisymmetric decomposition of $2 \times 2$ real and Hurwitz matrices (Blinn, 1996), and
the closed-form rational symmetric solution to the $2 \times 2$ continuous Lyapunov equation
$M^{\mathsf{T}} P + P M = -I_2$.

## Main declarations

- `Matrix.schurPairBlock`, `Matrix.IsRealSchurBlockGrouping`, `Matrix.IsRealSchurForm`,
  `Matrix.IsCanonicalRealSchurForm`: canonical $2 \times 2$ / trailing-$1 \times 1$ block index map
  `i ↦ i / 2`, general monotone $\{1, 2\}$-fiber real Schur block groupings, and fibered real Schur
  form predicates built on `Matrix.IsUpperBlockTriangularBy`.
- `Matrix.exists_canonicalRealSchurForm`, `Matrix.exists_realSchurForm`: for every real square
  matrix `M : Matrix (Fin n) (Fin n) ℝ`, existence of `Q ∈ orthogonalGroup (Fin n) ℝ` such that
  `T := Qᵀ * M * Q` (`M = Q * T * Qᵀ`) is in canonical (hence general) real Schur form, with
  characteristic-polynomial factorization and Hurwitz-stability equivalence across diagonal blocks.
- `Matrix.blinnMatrix2`, `Matrix.trace_blinnMatrix2`, `Matrix.det_blinnMatrix2`,
  `Matrix.isHurwitzStable_blinnMatrix2_iff`, `Matrix.exists_blinnMatrix2_of_isHurwitzStable`:
  Blinn's $4$-parameter planar matrix decomposition, exact trace and determinant identities,
  Hurwitz characterization, and surjectivity onto $2 \times 2$ Hurwitz matrices on the strict cone
  `R < 0`, `|r| < |R|`, `θ ∈ (-π / 2, π / 2)`.
- `Matrix.hurwitzLyapunov2`, `Matrix.isSymm_hurwitzLyapunov2`,
  `Matrix.lyapunov_eq_neg_one_hurwitzLyapunov2`, `Matrix.quadForm_hurwitzLyapunov2_ge`,
  `Matrix.quadForm_hurwitzLyapunov2_le`: closed-form rational symmetric positive-definite Lyapunov
  matrix solving `Mᵀ * P + P * M = -1` for every $2 \times 2$ Hurwitz matrix `M`.
- `Matrix.exists_isCanonicalRealSchurForm_fin_three_witness`,
  `Matrix.not_isHurwitzStable_blinnMatrix2_boundary_counterexample`: concrete non-vacuity and
  boundary-sharpness theorems under standard Lean axioms.
-/

public section

noncomputable section

open Polynomial
open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Real Schur Block Groupings and Predicates -/

section SchurGrouping

/-- Canonical pair-grouping map `Fin n → Fin ((n + 1) / 2)` sending index `i` to block `i / 2`,
partitioning `Fin n` into `n / 2` contiguous $2 \times 2$ blocks followed (when `n` is odd) by a
single trailing $1 \times 1$ block. -/
def schurPairBlock (n : ℕ) (i : Fin n) : Fin ((n + 1) / 2) :=
  ⟨i.1 / 2, by omega⟩

/-- Definitional expansion of `Matrix.schurPairBlock`. -/
theorem schurPairBlock_def (n : ℕ) (i : Fin n) :
    schurPairBlock n i = ⟨i.1 / 2, by omega⟩ := by rfl

/-- Underlying natural block index of `Matrix.schurPairBlock`. -/
@[simp, grind =]
theorem schurPairBlock_val (n : ℕ) (i : Fin n) :
    (schurPairBlock n i).1 = i.1 / 2 := by rfl

/-- Monotonicity of `Matrix.schurPairBlock`. -/
theorem monotone_schurPairBlock (n : ℕ) : Monotone (schurPairBlock n) :=
  fun _ _ hij ↦ Fin.le_iff_val_le_val.mpr (Nat.div_le_div_right (Fin.le_iff_val_le_val.mp hij))

/-- A block map `b : Fin n → Fin p` is a **real Schur block grouping** if it is monotone and every
block fiber `{i : Fin n // b i = a}` has cardinality `1` or `2`. -/
def IsRealSchurBlockGrouping {n p : ℕ} (b : Fin n → Fin p) : Prop :=
  Monotone b ∧ ∀ a : Fin p,
    1 ≤ Fintype.card {i : Fin n // b i = a} ∧ Fintype.card {i : Fin n // b i = a} ≤ 2

/-- Definitional expansion of `Matrix.IsRealSchurBlockGrouping`. -/
theorem isRealSchurBlockGrouping_def {n p : ℕ} (b : Fin n → Fin p) :
    IsRealSchurBlockGrouping b =
      (Monotone b ∧ ∀ a : Fin p,
        1 ≤ Fintype.card {i : Fin n // b i = a} ∧ Fintype.card {i : Fin n // b i = a} ≤ 2) := by
  rfl

/-- Characterization of `Matrix.IsRealSchurBlockGrouping`. -/
@[simp, grind =]
theorem isRealSchurBlockGrouping_iff {n p : ℕ} {b : Fin n → Fin p} :
    IsRealSchurBlockGrouping b ↔
      Monotone b ∧ ∀ a : Fin p,
        1 ≤ Fintype.card {i : Fin n // b i = a} ∧ Fintype.card {i : Fin n // b i = a} ≤ 2 := by
  rfl

/-- The canonical pair grouping `Matrix.schurPairBlock n` is a real Schur block grouping for every
dimension `n : ℕ`. -/
theorem isRealSchurBlockGrouping_schurPairBlock (n : ℕ) :
    IsRealSchurBlockGrouping (schurPairBlock n) := by
  refine ⟨monotone_schurPairBlock n, fun a ↦ ⟨?_, ?_⟩⟩
  · have hlt : 2 * a.1 < n := by omega
    refine Fintype.card_pos_iff.mpr ⟨⟨⟨2 * a.1, hlt⟩, ?_⟩⟩
    ext
    simp [schurPairBlock_val]
  · have hle : (Finset.univ.filter fun i : Fin n ↦ schurPairBlock n i = a).card ≤ 2 := by
      by_cases h1 : 2 * a.1 + 1 < n
      · have hsub : (Finset.univ.filter fun i : Fin n ↦ schurPairBlock n i = a) ⊆
            {⟨2 * a.1, by omega⟩, ⟨2 * a.1 + 1, h1⟩} := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
            schurPairBlock_val] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · have hsub : (Finset.univ.filter fun i : Fin n ↦ schurPairBlock n i = a) ⊆
            {⟨2 * a.1, by omega⟩} := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
            schurPairBlock_val] at hi
          simp only [Finset.mem_singleton, Fin.ext_iff]
          have hi2 := i.2
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
    simpa [Fintype.card_subtype] using hle

/-- A square real matrix `T : Matrix (Fin n) (Fin n) ℝ` is in **real Schur form** if it is upper
block-triangular with respect to some real Schur block grouping `b : Fin n → Fin p` of $1 \times 1$
and $2 \times 2$ diagonal blocks. -/
def IsRealSchurForm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (p : ℕ) (b : Fin n → Fin p), IsRealSchurBlockGrouping b ∧ T.IsUpperBlockTriangularBy b b

/-- Definitional expansion of `Matrix.IsRealSchurForm`. -/
theorem isRealSchurForm_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    T.IsRealSchurForm =
      ∃ (p : ℕ) (b : Fin n → Fin p),
        IsRealSchurBlockGrouping b ∧ T.IsUpperBlockTriangularBy b b := by rfl

/-- Characterization of `Matrix.IsRealSchurForm`. -/
@[simp, grind =]
theorem isRealSchurForm_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} :
    T.IsRealSchurForm ↔
      ∃ (p : ℕ) (b : Fin n → Fin p),
        IsRealSchurBlockGrouping b ∧ T.IsUpperBlockTriangularBy b b := by rfl

/-- A square real matrix `T : Matrix (Fin n) (Fin n) ℝ` is in **canonical real Schur form** if it
is upper block-triangular with respect to `Matrix.schurPairBlock n`. -/
def IsCanonicalRealSchurForm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  T.IsUpperBlockTriangularBy (schurPairBlock n) (schurPairBlock n)

/-- Definitional expansion of `Matrix.IsCanonicalRealSchurForm`. -/
theorem isCanonicalRealSchurForm_def {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) :
    T.IsCanonicalRealSchurForm =
      T.IsUpperBlockTriangularBy (schurPairBlock n) (schurPairBlock n) := by rfl

/-- Characterization of `Matrix.IsCanonicalRealSchurForm`. -/
@[simp, grind =]
theorem isCanonicalRealSchurForm_iff {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} :
    T.IsCanonicalRealSchurForm ↔
      T.IsUpperBlockTriangularBy (schurPairBlock n) (schurPairBlock n) := by rfl

/-- Every matrix in canonical real Schur form is in real Schur form. -/
theorem IsCanonicalRealSchurForm.isRealSchurForm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsCanonicalRealSchurForm) : T.IsRealSchurForm :=
  ⟨(n + 1) / 2, schurPairBlock n, isRealSchurBlockGrouping_schurPairBlock n, hT⟩

end SchurGrouping

/-! ### 2. Full Real Schur Block-Triangular Decomposition -/

section RealSchurDecomposition

private lemma exists_real_eigenvector_of_odd {d : ℕ} (hodd : Odd d)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (μ : ℝ) (u : EuclideanSpace ℝ (Fin d)), ‖u‖ = 1 ∧ M *ᵥ u.ofLp = μ • u.ofLp := by
  have hdeg : Odd M.charpoly.natDegree := by simpa [Matrix.charpoly_natDegree_eq_dim] using hodd
  obtain ⟨μ, hμ⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := M.charpoly) hdeg
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hμ
  have hneg : scalar (Fin d) μ - M = -(M - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hμ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hv_eig : M *ᵥ v = μ • v :=
    sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)
  let u_raw : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hnorm_ne : ‖u_raw‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  let u : EuclideanSpace ℝ (Fin d) := (‖u_raw‖⁻¹ : ℝ) • u_raw
  refine ⟨μ, u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hnorm_ne]
  · change M *ᵥ ((‖u_raw‖⁻¹ : ℝ) • v) = μ • ((‖u_raw‖⁻¹ : ℝ) • v)
    rw [mulVec_smul, hv_eig, smul_comm]

private lemma exists_complex_eigenpair {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (z : ℂ) (w : Fin d → ℂ), w ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
  let Mℂ : Matrix (Fin d) (Fin d) ℂ := M.map (algebraMap ℝ ℂ)
  have hdeg : Mℂ.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic Mℂ).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact mod_cast Nat.ne_of_gt hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Mℂ.charpoly hdeg
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hz
  have hneg : scalar (Fin d) z - Mℂ = -(Mℂ - z • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hz
  obtain ⟨w, hw_ne, hw_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hz.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hw_sub : Mℂ *ᵥ w - z • w = 0 := by
    simpa [sub_mulVec, smul_mulVec, one_mulVec] using hw_ker
  exact ⟨z, w, hw_ne, sub_eq_zero.mp hw_sub⟩

private lemma real_imag_eigenpair {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {z : ℂ}
    {w : Fin d → ℂ} (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    let u : Fin d → ℝ := fun i ↦ (w i).re
    let v : Fin d → ℝ := fun i ↦ (w i).im
    (M *ᵥ u = z.re • u - z.im • v) ∧ (M *ᵥ v = z.im • u + z.re • v) := by
  intro u v
  constructor
  · ext i
    have hi := congrArg Complex.re (congrFun hw i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi ⊢
    linarith
  · ext i
    have hi := congrArg Complex.im (congrFun hw i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
    linarith

private lemma odd_trailing_step {m : ℕ} (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    ∃ Q1 ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ,
      ∀ j : Fin (2 * m + 1), j.1 < 2 * m → (Q1ᵀ * M * Q1) (Fin.last (2 * m)) j = 0 := by
  obtain ⟨μ, u, hu_norm, hu_eig⟩ := exists_real_eigenvector_of_odd ⟨m, rfl⟩ Mᵀ
  have horth : Orthonormal ℝ (({Fin.last (2 * m)} : Set (Fin (2 * m + 1))).domRestrict
      fun _ ↦ u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    subst hi hj
    simp [inner_self_eq_norm_sq_to_K, hu_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hblast : b (Fin.last (2 * m)) = u := hb _ (Set.mem_singleton _)
  let Q1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    (EuclideanSpace.basisFun (Fin (2 * m + 1)) ℝ).toBasis.toMatrix b.toBasis
  have hQ1 : Q1 ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ := by
    have hU :=
      (EuclideanSpace.basisFun (Fin (2 * m + 1)) ℝ).toMatrix_orthonormalBasis_mem_unitary b
    rw [mem_orthogonalGroup_iff]
    simpa [Q1, mem_unitaryGroup_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU
  have hQ1_apply (r c) : Q1 r c = (b c).ofLp r := by simp [Q1, Module.Basis.toMatrix_apply]
  refine ⟨Q1, hQ1, fun j hj ↦ ?_⟩
  have hj_ne : j ≠ Fin.last (2 * m) := fun h ↦ by subst h; simp [Fin.last] at hj
  have horth_j : ⟪u, b j⟫_ℝ = 0 := by
    rw [← hblast]
    exact b.orthonormal.2 hj_ne.symm
  have hrow : (Q1ᵀ * M * Q1) (Fin.last (2 * m)) j = μ * ⟪u, b j⟫_ℝ := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, hQ1_apply, hblast]
    have hsum : (∑ x, (∑ y, u.ofLp y * M y x) * (b j).ofLp x) =
        ∑ x, (Mᵀ *ᵥ u.ofLp) x * (b j).ofLp x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    rw [hsum, hu_eig, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  rw [hrow, horth_j, mul_zero]

private lemma leading_one_step {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (μ : ℝ) (u : EuclideanSpace ℝ (Fin (d + 1))) (hu_norm : ‖u‖ = 1)
    (hu_eig : M *ᵥ u.ofLp = μ • u.ofLp) :
    ∃ Q1 ∈ orthogonalGroup (Fin (d + 1)) ℝ,
      ∀ i : Fin d, (Q1ᵀ * M * Q1) i.succ 0 = 0 := by
  have horth : Orthonormal ℝ (({0} : Set (Fin (d + 1))).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    subst hi hj
    simp [inner_self_eq_norm_sq_to_K, hu_norm]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb0 : b 0 = u := hb 0 (Set.mem_singleton 0)
  let Q1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.toMatrix b.toBasis
  have hQ1 : Q1 ∈ orthogonalGroup (Fin (d + 1)) ℝ := by
    have hU :=
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toMatrix_orthonormalBasis_mem_unitary b
    rw [mem_orthogonalGroup_iff]
    simpa [Q1, mem_unitaryGroup_iff, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU
  have hQ1_apply (r c) : Q1 r c = (b c).ofLp r := by simp [Q1, Module.Basis.toMatrix_apply]
  refine ⟨Q1, hQ1, fun i ↦ ?_⟩
  have hMQ1_col0 : ∀ r, (M * Q1) r 0 = μ * u.ofLp r := fun r ↦ by
    rw [Matrix.mul_apply, show (∑ k, M r k * Q1 k 0) = (M *ᵥ u.ofLp) r by
      simp [mulVec, dotProduct, hQ1_apply, hb0], hu_eig]; rfl
  have hcol : (Q1ᵀ * M * Q1) i.succ 0 = μ * ⟪b i.succ, b 0⟫_ℝ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, hb0, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transpose_apply, hQ1_apply, hMQ1_col0 k, RCLike.inner_apply, conj_trivial]
    ring
  rw [hcol, b.orthonormal.2 (Fin.succ_ne_zero i), mul_zero]

private lemma even_leading_two_step {m : ℕ}
    (M : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ) :
    ∃ Q1 ∈ orthogonalGroup (Fin (2 * m + 2)) ℝ,
      ∀ i j : Fin (2 * m + 2), j.1 < 2 → 2 ≤ i.1 → (Q1ᵀ * M * Q1) i j = 0 := by
  obtain ⟨z, w, hw_ne, hw_eig⟩ := exists_complex_eigenpair (by omega) M
  obtain ⟨hu_eq, hv_eq⟩ := real_imag_eigenpair hw_eig
  let u : EuclideanSpace ℝ (Fin (2 * m + 2)) := WithLp.toLp 2 (fun i ↦ (w i).re)
  let v : EuclideanSpace ℝ (Fin (2 * m + 2)) := WithLp.toLp 2 (fun i ↦ (w i).im)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hw_ne
    ext i
    apply Complex.ext
    · exact congrFun (congrArg WithLp.ofLp h0.1) i
    · exact congrFun (congrArg WithLp.ofLp h0.2) i
  by_cases hlin : LinearIndependent ℝ ![u, v]
  · let S : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * m + 2))) :=
      Submodule.span ℝ (Set.range ![u, v])
    have hdimS : Module.finrank ℝ S = 2 := by
      simpa [S] using finrank_span_eq_card hlin
    let bS := stdOrthonormalBasis ℝ S
    let idx0 : Fin (Module.finrank ℝ S) := ⟨0, by omega⟩
    let idx1 : Fin (Module.finrank ℝ S) := ⟨1, by omega⟩
    have hidx01 : idx0 ≠ idx1 := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [idx0, idx1] at hv
      omega
    have h10_fin : (1 : Fin (2 * m + 2)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 2)] at hv
    let v2 : Fin (2 * m + 2) → EuclideanSpace ℝ (Fin (2 * m + 2)) :=
      fun k ↦ if k = 0 then (bS idx0).1 else (bS idx1).1
    have horth2 : Orthonormal ℝ (({0, 1} : Set (Fin (2 * m + 2))).domRestrict v2) := by
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
        rcases hi with rfl | rfl
        · simp only [Set.domRestrict, v2, ↓reduceIte, Submodule.norm_coe]
          exact bS.orthonormal.1 idx0
        · simp only [Set.domRestrict, v2, h10_fin, ↓reduceIte, Submodule.norm_coe]
          exact bS.orthonormal.1 idx1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij
        · simp only [Set.domRestrict, v2, ↓reduceIte, h10_fin]
          exact bS.orthonormal.2 hidx01
        · simp only [Set.domRestrict, v2, ↓reduceIte, h10_fin]
          exact bS.orthonormal.2 hidx01.symm
        · exact absurd rfl hij
    obtain ⟨b, hb⟩ := horth2.exists_orthonormalBasis_extension_of_card_eq
      (by simp [finrank_euclideanSpace])
    have hb0_mem : b 0 ∈ S := by
      have h := hb 0 (by simp)
      simp only [v2, ↓reduceIte] at h
      rw [h]; exact (bS idx0).2
    have hb1_mem : b 1 ∈ S := by
      have h := hb 1 (by simp)
      simp only [v2, h10_fin, ↓reduceIte] at h
      rw [h]; exact (bS idx1).2
    have hM_inv : ∀ x ∈ S, (WithLp.toLp 2 (M *ᵥ x.ofLp) :
        EuclideanSpace ℝ (Fin (2 * m + 2))) ∈ S := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro y ⟨k, rfl⟩
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
        · simp only [Matrix.cons_val_zero]
          have : (WithLp.toLp 2 (M *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin (2 * m + 2))) =
              z.re • u - z.im • v := by ext i; exact congrFun hu_eq i
          rw [this]
          exact S.sub_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          have : (WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin (2 * m + 2))) =
              z.im • u + z.re • v := by ext i; exact congrFun hv_eq i
          rw [this]
          exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
            (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
      · simp
      · intro x₁ x₂ _ _ ih₁ ih₂
        have : (WithLp.toLp 2 (M *ᵥ (x₁ + x₂).ofLp) : EuclideanSpace ℝ (Fin (2 * m + 2))) =
            WithLp.toLp 2 (M *ᵥ x₁.ofLp) + WithLp.toLp 2 (M *ᵥ x₂.ofLp) := by
          ext i; simp [mulVec_add]
        rw [this]; exact S.add_mem ih₁ ih₂
      · intro c x₁ _ ih₁
        have : (WithLp.toLp 2 (M *ᵥ (c • x₁).ofLp) : EuclideanSpace ℝ (Fin (2 * m + 2))) =
            c • WithLp.toLp 2 (M *ᵥ x₁.ofLp) := by
          ext i; simp [mulVec_smul]
        rw [this]; exact S.smul_mem c ih₁
    have hS_span_b : S ≤ Submodule.span ℝ {(b 0 : EuclideanSpace ℝ _), b 1} := by
      have hle : Submodule.span ℝ {(b 0 : EuclideanSpace ℝ _), b 1} ≤ S := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl) <;> assumption
      have hlin_b : LinearIndependent ℝ (b ∘ ![0, 1]) := by
        refine (b.orthonormal.comp ![0, 1] ?_).linearIndependent
        intro i j hij
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
        · rfl
        · exact absurd hij.symm h10_fin
        · exact absurd hij h10_fin
        · rfl
      have hdim_b : Module.finrank ℝ (Submodule.span ℝ {(b 0 : EuclideanSpace ℝ _), b 1}) = 2 := by
        have hset : ({(b 0 : EuclideanSpace ℝ _), b 1} : Set _) = Set.range (b ∘ ![0, 1]) := by
          ext x; simp [eq_comm]
        rw [hset, finrank_span_eq_card hlin_b, Fintype.card_fin]
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).ge
    let Q1 : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
      (EuclideanSpace.basisFun (Fin (2 * m + 2)) ℝ).toBasis.toMatrix b.toBasis
    have hQ1 : Q1 ∈ orthogonalGroup (Fin (2 * m + 2)) ℝ := by
      have hU :=
        (EuclideanSpace.basisFun (Fin (2 * m + 2)) ℝ).toMatrix_orthonormalBasis_mem_unitary b
      rw [mem_orthogonalGroup_iff]
      simpa [Q1, mem_unitaryGroup_iff, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hU
    have hQ1_apply (r c) : Q1 r c = (b c).ofLp r := by simp [Q1, Module.Basis.toMatrix_apply]
    refine ⟨Q1, hQ1, fun i j hj hi ↦ ?_⟩
    have hj01 : j = 0 ∨ j = 1 := by
      have hjv : j.1 = 0 ∨ j.1 = 1 := by omega
      rcases hjv with hj0 | hj1
      · left; exact Fin.ext (by simpa using hj0)
      · right; exact Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 2), hj1])
    have hbj_mem : b j ∈ S := by rcases hj01 with rfl | rfl <;> assumption
    have hMbj_span := hS_span_b (hM_inv (b j) hbj_mem)
    rw [Submodule.mem_span_pair] at hMbj_span
    obtain ⟨c₀, c₁, hc⟩ := hMbj_span
    have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
    have hi1 : i ≠ 1 := fun h ↦ by
      subst h
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 2)] at hi
    have horth_i : ⟪b i, WithLp.toLp 2 (M *ᵥ (b j).ofLp)⟫_ℝ = 0 := by
      rw [← hc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        b.orthonormal.2 hi0, b.orthonormal.2 hi1, mul_zero, mul_zero, add_zero]
    have hentry : (Q1ᵀ * M * Q1) i j = ⟪b i, WithLp.toLp 2 (M *ᵥ (b j).ofLp)⟫_ℝ := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [transpose_apply, hQ1_apply, Matrix.mul_apply, RCLike.inner_apply, conj_trivial]
      simp only [mulVec, dotProduct, hQ1_apply]
      ring
    rw [hentry, horth_i]
  · have hreal_eig : ∃ (μ : ℝ) (u0 : EuclideanSpace ℝ (Fin (2 * m + 2))),
        ‖u0‖ = 1 ∧ M *ᵥ u0.ofLp = μ • u0.ofLp := by
      rcases huv_ne with hu0 | hv0
      · have hv_dep : ∃ c : ℝ, v = c • u := by
          by_contra hnd
          apply hlin
          rw [LinearIndependent.pair_iff' hu0]
          intro c hc
          exact hnd ⟨c, hc.symm⟩
        obtain ⟨c, hc⟩ := hv_dep
        have hMu : M *ᵥ u.ofLp = (z.re - z.im * c) • u.ofLp := by
          have hvc : (fun i ↦ (w i).im) = c • u.ofLp := congrArg WithLp.ofLp hc
          rw [hu_eq, hvc, smul_smul, ← sub_smul]
        let u0 := (‖u‖⁻¹ : ℝ) • u
        have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
        refine ⟨z.re - z.im * c, u0, ?_, ?_⟩
        · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hnorm]
        · change M *ᵥ ((‖u‖⁻¹ : ℝ) • u.ofLp) = _ • ((‖u‖⁻¹ : ℝ) • u.ofLp)
          rw [mulVec_smul, hMu, smul_comm]
      · have hu_dep : ∃ c : ℝ, u = c • v := by
          by_contra hnd
          apply hlin
          rw [LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' hv0]
          intro c hc
          exact hnd ⟨c, hc.symm⟩
        obtain ⟨c, hc⟩ := hu_dep
        have hMv : M *ᵥ v.ofLp = (z.im * c + z.re) • v.ofLp := by
          have huc : (fun i ↦ (w i).re) = c • v.ofLp := congrArg WithLp.ofLp hc
          rw [hv_eq, huc, smul_smul, ← add_smul]
        let v0 := (‖v‖⁻¹ : ℝ) • v
        have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        refine ⟨z.im * c + z.re, v0, ?_, ?_⟩
        · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hnorm]
        · change M *ᵥ ((‖v‖⁻¹ : ℝ) • v.ofLp) = _ • ((‖v‖⁻¹ : ℝ) • v.ofLp)
          rw [mulVec_smul, hMv, smul_comm]
    obtain ⟨μ₁, u₁, hu₁_norm, hu₁_eig⟩ := hreal_eig
    obtain ⟨Qa, hQa, hQa_col0⟩ := leading_one_step M μ₁ u₁ hu₁_norm hu₁_eig
    let B : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ := Qaᵀ * M * Qa
    let B' : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := B.submatrix Fin.succ Fin.succ
    obtain ⟨μ₂, u₂, hu₂_norm, hu₂_eig⟩ := exists_real_eigenvector_of_odd ⟨m, rfl⟩ B'
    obtain ⟨Qb, hQb, hQb_col0⟩ := leading_one_step B' μ₂ u₂ hu₂_norm hu₂_eig
    let e1 : Fin 1 ⊕ Fin (2 * m + 1) ≃ Fin (2 * m + 2) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (2 * m + 1)))
    have he1_inl (i : Fin 1) : e1 (Sum.inl i) = 0 := by
      ext; simp [e1, finSumFinEquiv_apply_left, Fin.eq_zero i]
    have he1_inr (j : Fin (2 * m + 1)) : e1 (Sum.inr j) = j.succ := Fin.ext (by simp [e1])
    let Qext : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
      reindex e1 e1 (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Qb)
    have hQext_t : Qextᵀ = reindex e1 e1 (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Qbᵀ) := by
      ext i j
      rcases hi : e1.symm i with a | a <;> rcases hj : e1.symm j with b | b <;>
        simp [Qext, hi, hj, Fin.eq_zero]
    have hQext : Qext ∈ orthogonalGroup (Fin (2 * m + 2)) ℝ := by
      rw [mem_orthogonalGroup_iff, hQext_t]
      have hQb_ort : Qb * Qbᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQb
      change (Matrix.reindexRingEquiv ℝ e1) (fromBlocks 1 0 0 Qb) *
          (Matrix.reindexRingEquiv ℝ e1) (fromBlocks 1 0 0 Qbᵀ) = 1
      rw [← map_mul, fromBlocks_multiply]
      simp [hQb_ort, fromBlocks_one]
    refine ⟨Qa * Qext, Submonoid.mul_mem _ hQa hQext, ?_⟩
    let A := (Qa * Qext)ᵀ * M * (Qa * Qext)
    have hB_sub : B.submatrix e1 e1 =
        fromBlocks (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inl))
          (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inr)) 0 B' := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, submatrix_apply, he1_inl, he1_inr]
        exact hQa_col0 i
      · simp only [fromBlocks_apply₂₂, B', submatrix_apply, he1_inr]
    have hA_sub : A.submatrix e1 e1 =
        fromBlocks (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inl))
          (B.submatrix (e1 ∘ Sum.inl) (e1 ∘ Sum.inr) * Qb) 0 (Qbᵀ * B' * Qb) := by
      have hconj : A.submatrix e1 e1 =
          Qextᵀ.submatrix e1 e1 * B.submatrix e1 e1 * Qext.submatrix e1 e1 := by
        rw [show A = Qextᵀ * B * Qext by simp only [A, B, transpose_mul, Matrix.mul_assoc]]
        change (Matrix.reindexRingEquiv ℝ e1.symm) (Qextᵀ * B * Qext) = _
        rw [map_mul, map_mul]; rfl
      have hQext_s : Qext.submatrix e1 e1 = fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Qb := by
        ext i j; simp [Qext]
      have hQext_ts : Qextᵀ.submatrix e1 e1 =
          fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Qbᵀ := by
        rw [hQext_t]; ext i j; simp
      rw [hconj, hQext_ts, hQext_s, hB_sub, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    have hA_col0 : ∀ i : Fin (2 * m + 1), A i.succ 0 = 0 := fun i ↦ by
      simpa [he1_inl, he1_inr] using congrFun (congrFun hA_sub (Sum.inr i)) (Sum.inl 0)
    have hA_succ : A.submatrix Fin.succ Fin.succ = Qbᵀ * B' * Qb := by
      ext i j; simpa [he1_inr] using congrFun (congrFun hA_sub (Sum.inr i)) (Sum.inr j)
    intro i j hj hi
    have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at hi
    obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
    by_cases hj0 : j = 0
    · subst hj0
      exact hA_col0 i'
    · obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      have hj'0 : j' = 0 := by
        ext
        simp only [Fin.val_succ] at hj
        simp only [Fin.val_zero]
        omega
      subst hj'0
      have hi'0 : i' ≠ 0 := fun h ↦ by
        subst h
        simp only [Fin.val_succ, Fin.val_zero] at hi
        omega
      obtain ⟨i'', rfl⟩ := Fin.eq_succ_of_ne_zero hi'0
      change (A.submatrix Fin.succ Fin.succ) i''.succ 0 = 0
      rw [hA_succ]
      exact hQb_col0 i''

private lemma canonical_real_schur_even :
    ∀ (m : ℕ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
      ∃ Q ∈ orthogonalGroup (Fin (2 * m)) ℝ, (Qᵀ * M * Q).IsCanonicalRealSchurForm
  | 0, _ => by
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    intro i; exact Fin.elim0 i
  | m + 1, M => by
    obtain ⟨Q1, hQ1, hQ1_zero⟩ := even_leading_two_step M
    let B : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ := Q1ᵀ * M * Q1
    let e2 : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * m + 2) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 2 (2 * m)))
    have he2_inl (i : Fin 2) : (e2 (Sum.inl i)).1 = i.1 := by
      simp [e2, finSumFinEquiv_apply_left]
    have he2_inr (j : Fin (2 * m)) : (e2 (Sum.inr j)).1 = 2 + j.1 := by
      simp [e2, finSumFinEquiv_apply_right, Nat.add_comm]
    let B22 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := B.submatrix (e2 ∘ Sum.inr) (e2 ∘ Sum.inr)
    obtain ⟨Q2, hQ2, hQ2_schur⟩ := canonical_real_schur_even m B22
    let Qext : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℝ :=
      reindex e2 e2 (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q2)
    have hQext_t : Qextᵀ = reindex e2 e2 (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q2ᵀ) := by
      ext i j
      rcases hi : e2.symm i with a | a <;> rcases hj : e2.symm j with b | b <;>
        simp only [Qext, transpose_apply, reindex_apply, submatrix_apply, hi, hj]
      · by_cases hab : a = b <;> simp [hab, eq_comm]
      · rfl
      · rfl
      · rfl
    have hQext : Qext ∈ orthogonalGroup (Fin (2 * m + 2)) ℝ := by
      rw [mem_orthogonalGroup_iff, hQext_t]
      have hQ2_ort : Q2 * Q2ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ2
      change (Matrix.reindexRingEquiv ℝ e2) (fromBlocks 1 0 0 Q2) *
          (Matrix.reindexRingEquiv ℝ e2) (fromBlocks 1 0 0 Q2ᵀ) = 1
      rw [← map_mul, fromBlocks_multiply]
      simp [hQ2_ort, fromBlocks_one]
    refine ⟨Q1 * Qext, Submonoid.mul_mem _ hQ1 hQext, ?_⟩
    let A := (Q1 * Qext)ᵀ * M * (Q1 * Qext)
    have hB_sub : B.submatrix e2 e2 =
        fromBlocks (B.submatrix (e2 ∘ Sum.inl) (e2 ∘ Sum.inl))
          (B.submatrix (e2 ∘ Sum.inl) (e2 ∘ Sum.inr)) 0 B22 := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, submatrix_apply]
        exact hQ1_zero (e2 (Sum.inr i)) (e2 (Sum.inl j))
          (by rw [he2_inl]; exact j.2) (by rw [he2_inr]; omega)
      · rfl
    have hA_sub : A.submatrix e2 e2 =
        fromBlocks (B.submatrix (e2 ∘ Sum.inl) (e2 ∘ Sum.inl))
          (B.submatrix (e2 ∘ Sum.inl) (e2 ∘ Sum.inr) * Q2) 0 (Q2ᵀ * B22 * Q2) := by
      have hconj : A.submatrix e2 e2 =
          Qextᵀ.submatrix e2 e2 * B.submatrix e2 e2 * Qext.submatrix e2 e2 := by
        rw [show A = Qextᵀ * B * Qext by simp only [A, B, transpose_mul, Matrix.mul_assoc]]
        change (Matrix.reindexRingEquiv ℝ e2.symm) (Qextᵀ * B * Qext) = _
        rw [map_mul, map_mul]; rfl
      have hQext_s : Qext.submatrix e2 e2 = fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q2 := by
        ext i j; simp [Qext]
      have hQext_ts : Qextᵀ.submatrix e2 e2 =
          fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 Q2ᵀ := by
        rw [hQext_t]; ext i j; simp
      rw [hconj, hQext_ts, hQext_s, hB_sub, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    intro i j hlt
    rw [Fin.lt_def, schurPairBlock_val, schurPairBlock_val] at hlt
    change A i j = 0
    by_cases hj2 : j.1 < 2
    · have hi2 : 2 ≤ i.1 := by omega
      let i' : Fin (2 * m) := ⟨i.1 - 2, by omega⟩
      let j' : Fin 2 := ⟨j.1, hj2⟩
      have hi_eq : e2 (Sum.inr i') = i := Fin.ext (by rw [he2_inr]; dsimp [i']; omega)
      have hj_eq : e2 (Sum.inl j') = j := Fin.ext (by rw [he2_inl])
      simpa [hi_eq, hj_eq] using congrFun (congrFun hA_sub (Sum.inr i')) (Sum.inl j')
    · have hi2 : 2 ≤ i.1 := by omega
      let i' : Fin (2 * m) := ⟨i.1 - 2, by omega⟩
      let j' : Fin (2 * m) := ⟨j.1 - 2, by omega⟩
      have hi_eq : e2 (Sum.inr i') = i := Fin.ext (by rw [he2_inr]; dsimp [i']; omega)
      have hj_eq : e2 (Sum.inr j') = j := Fin.ext (by rw [he2_inr]; dsimp [j']; omega)
      have h22 : (Q2ᵀ * B22 * Q2) i' j' = 0 := by
        apply hQ2_schur
        rw [Fin.lt_def, schurPairBlock_val, schurPairBlock_val]
        dsimp [i', j']
        omega
      have hent := congrFun (congrFun hA_sub (Sum.inr i')) (Sum.inr j')
      simpa [hi_eq, hj_eq, h22] using hent

private lemma canonical_real_schur_odd (m : ℕ)
    (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) :
    ∃ Q ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ, (Qᵀ * M * Q).IsCanonicalRealSchurForm := by
  obtain ⟨Q1, hQ1, hQ1_last⟩ := odd_trailing_step M
  let B : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := Q1ᵀ * M * Q1
  let el : Fin (2 * m) ⊕ Fin 1 ≃ Fin (2 * m + 1) := finSumFinEquiv
  have hel_inl (i : Fin (2 * m)) : (el (Sum.inl i)).1 = i.1 := by
    simp [el, finSumFinEquiv_apply_left]
  have hel_inr (j : Fin 1) : el (Sum.inr j) = Fin.last (2 * m) := by
    ext; simp [el, finSumFinEquiv_apply_right, Fin.eq_zero j]
  let B11 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := B.submatrix (el ∘ Sum.inl) (el ∘ Sum.inl)
  obtain ⟨Q2, hQ2, hQ2_schur⟩ := canonical_real_schur_even m B11
  let Qext : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
    reindex el el (fromBlocks Q2 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hQext_t : Qextᵀ = reindex el el (fromBlocks Q2ᵀ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j
    rcases hi : el.symm i with a | a <;> rcases hj : el.symm j with b | b <;>
      simp [Qext, hi, hj, Fin.eq_zero]
  have hQext : Qext ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ := by
    rw [mem_orthogonalGroup_iff, hQext_t]
    have hQ2_ort : Q2 * Q2ᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ2
    change (Matrix.reindexRingEquiv ℝ el) (fromBlocks Q2 0 0 1) *
        (Matrix.reindexRingEquiv ℝ el) (fromBlocks Q2ᵀ 0 0 1) = 1
    rw [← map_mul, fromBlocks_multiply]
    simp [hQ2_ort, fromBlocks_one]
  refine ⟨Q1 * Qext, Submonoid.mul_mem _ hQ1 hQext, ?_⟩
  let A := (Q1 * Qext)ᵀ * M * (Q1 * Qext)
  have hB_sub : B.submatrix el el =
      fromBlocks B11 (B.submatrix (el ∘ Sum.inl) (el ∘ Sum.inr)) 0
        (B.submatrix (el ∘ Sum.inr) (el ∘ Sum.inr)) := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp only [fromBlocks_apply₂₁, Matrix.zero_apply, submatrix_apply, hel_inr]
      exact hQ1_last (el (Sum.inl j)) (by rw [hel_inl]; exact j.2)
    · rfl
  have hA_sub : A.submatrix el el =
      fromBlocks (Q2ᵀ * B11 * Q2) (Q2ᵀ * B.submatrix (el ∘ Sum.inl) (el ∘ Sum.inr)) 0
        (B.submatrix (el ∘ Sum.inr) (el ∘ Sum.inr)) := by
    have hconj : A.submatrix el el =
        Qextᵀ.submatrix el el * B.submatrix el el * Qext.submatrix el el := by
      rw [show A = Qextᵀ * B * Qext by simp only [A, B, transpose_mul, Matrix.mul_assoc]]
      change (Matrix.reindexRingEquiv ℝ el.symm) (Qextᵀ * B * Qext) = _
      rw [map_mul, map_mul]; rfl
    have hQext_s : Qext.submatrix el el = fromBlocks Q2 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; simp [Qext]
    have hQext_ts : Qextᵀ.submatrix el el =
        fromBlocks Q2ᵀ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hQext_t]; ext i j; simp
    rw [hconj, hQext_ts, hQext_s, hB_sub, fromBlocks_multiply, fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  intro i j hlt
  rw [Fin.lt_def, schurPairBlock_val, schurPairBlock_val] at hlt
  change A i j = 0
  have hj_lt : j.1 < 2 * m := by have := i.2; omega
  let j' : Fin (2 * m) := ⟨j.1, hj_lt⟩
  have hj_eq : el (Sum.inl j') = j := Fin.ext (by rw [hel_inl])
  by_cases hi_lt : i.1 < 2 * m
  · let i' : Fin (2 * m) := ⟨i.1, hi_lt⟩
    have hi_eq : el (Sum.inl i') = i := Fin.ext (by rw [hel_inl])
    have h11 : (Q2ᵀ * B11 * Q2) i' j' = 0 := by
      apply hQ2_schur
      rw [Fin.lt_def, schurPairBlock_val, schurPairBlock_val]
      exact hlt
    have hent := congrFun (congrFun hA_sub (Sum.inl i')) (Sum.inl j')
    simpa [hi_eq, hj_eq, h11] using hent
  · have hi_eq : el (Sum.inr 0) = i := by
      rw [hel_inr]
      exact Fin.ext (by have := i.2; simp [Fin.last]; omega)
    simpa [hi_eq, hj_eq] using congrFun (congrFun hA_sub (Sum.inr 0)) (Sum.inl j')

/-- **Canonical Real Schur Decomposition** (Horn and Johnson, *Matrix Analysis*, Theorem 2.3.4):
every square real matrix `M : Matrix (Fin n) (Fin n) ℝ` admits an orthogonal matrix
`Q ∈ orthogonalGroup (Fin n) ℝ` such that `T := Qᵀ * M * Q` satisfies `M = Q * T * Qᵀ`, is in
canonical real Schur form (`T.IsCanonicalRealSchurForm`), has characteristic polynomial equal to
the product of the characteristic polynomials of its diagonal blocks, and is Hurwitz stable if and
only if every diagonal block is Hurwitz stable. -/
theorem exists_canonicalRealSchurForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ,
      let T := Qᵀ * M * Q
      M = Q * T * Qᵀ ∧
      T.IsCanonicalRealSchurForm ∧
      M.charpoly = ∏ a : Fin ((n + 1) / 2),
        (T.diagFiberBlock (schurPairBlock n) (schurPairBlock n) a).charpoly ∧
      (M.IsHurwitzStable ↔ ∀ a : Fin ((n + 1) / 2),
        (T.diagFiberBlock (schurPairBlock n) (schurPairBlock n) a).IsHurwitzStable) := by
  have hex : ∃ Q ∈ orthogonalGroup (Fin n) ℝ, (Qᵀ * M * Q).IsCanonicalRealSchurForm := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact canonical_real_schur_even m M
    · exact canonical_real_schur_odd m M
  obtain ⟨Q, hQ, hT⟩ := hex
  have hQ_mul : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ
  have hM_eq : M = Q * (Qᵀ * M * Q) * Qᵀ := by
    calc M = (Q * Qᵀ) * M * (Q * Qᵀ) := by simp [hQ_mul]
      _ = Q * (Qᵀ * M * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
  have hchar_eq : (Qᵀ * M * Q).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_mul, Matrix.one_mul]
  refine ⟨Q, hQ, hM_eq, hT, ?_, ?_⟩
  · rw [← hchar_eq]
    exact hT.charpoly_eq_prod
  · have hiff : (Qᵀ * M * Q).IsHurwitzStable ↔ M.IsHurwitzStable := by
      simp only [isHurwitzStable_iff, hchar_eq]
    exact hiff.symm.trans hT.isHurwitzStable_iff

/-- **Real Schur Decomposition**: every square real matrix `M : Matrix (Fin n) (Fin n) ℝ` is
orthogonally conjugate to a matrix `T` in `Matrix.IsRealSchurForm`. -/
theorem exists_realSchurForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ,
      M = Q * (Qᵀ * M * Q) * Qᵀ ∧ (Qᵀ * M * Q).IsRealSchurForm := by
  obtain ⟨Q, hQ, hM, hT, -, -⟩ := exists_canonicalRealSchurForm M
  exact ⟨Q, hQ, hM, hT.isRealSchurForm⟩

/-- **Three-dimensional real Schur diagonal root property**: for any $3 \times 3$ matrix `T` in
real Schur form (`T.IsRealSchurForm`), either `T 0 0` or `T 2 2` is a real root of `T.charpoly`. -/
theorem IsRealSchurForm.eval_charpoly_diag_zero_fin_three {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : T.IsRealSchurForm) :
    T.charpoly.eval (T 0 0) = 0 ∨ T.charpoly.eval (T 2 2) = 0 := by
  obtain ⟨p, b, ⟨hmono, hcard⟩, htri⟩ := hT
  have hne02 : b 0 ≠ b 2 := by
    intro heq
    have hall : ∀ i : Fin 3, b i = b 0 := fun i ↦
      le_antisymm (heq ▸ hmono (by omega : i ≤ 2)) (hmono (by omega : (0 : Fin 3) ≤ i))
    have hc3 : Fintype.card {i : Fin 3 // b i = b 0} = 3 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_fin]
    have hle2 := (hcard (b 0)).2
    omega
  have hlt02 : b 0 < b 2 := lt_of_le_of_ne (hmono (by omega : (0 : Fin 3) ≤ 2)) hne02
  by_cases h01 : b 0 = b 1
  · right
    have h12 : b 1 < b 2 := h01 ▸ hlt02
    have h20 : T 2 0 = 0 := htri 2 0 hlt02
    have h21 : T 2 1 = 0 := htri 2 1 h12
    rw [Matrix.eval_charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three, h20, h21]
    ring
  · left
    have h01_lt : b 0 < b 1 := lt_of_le_of_ne (hmono (by omega : (0 : Fin 3) ≤ 1)) h01
    have h10 : T 1 0 = 0 := htri 1 0 h01_lt
    have h20 : T 2 0 = 0 := htri 2 0 hlt02
    rw [Matrix.eval_charpoly_fin_three, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three, h10, h20]
    ring

end RealSchurDecomposition

/-! ### 3. Blinn's Planar Symmetric–Antisymmetric Decomposition and Hurwitz Cone -/

section BlinnPlanar

/-- **Blinn's $2 \times 2$ matrix parameterization** (Blinn, 1996): decomposes a $2 \times 2$ real
matrix into a scaled rotation `R * [[cos θ, sin θ], [-sin θ, cos θ]]` plus a scaled reflection
`r * [[cos φ, sin φ], [sin φ, -cos φ]]`. -/
def blinnMatrix2 (R r θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![R * Real.cos θ + r * Real.cos φ, R * Real.sin θ + r * Real.sin φ],
              ![-R * Real.sin θ + r * Real.sin φ, R * Real.cos θ - r * Real.cos φ]]

/-- Definitional expansion of `Matrix.blinnMatrix2`. -/
theorem blinnMatrix2_def (R r θ φ : ℝ) :
    blinnMatrix2 R r θ φ =
      Matrix.of ![![R * Real.cos θ + r * Real.cos φ, R * Real.sin θ + r * Real.sin φ],
                  ![-R * Real.sin θ + r * Real.sin φ, R * Real.cos θ - r * Real.cos φ]] := by rfl

/-- Exact trace identity $\mathrm{Tr}(\mathcal{M}(R, r, \theta, \phi)) = 2 R \cos\theta$. -/
@[simp]
theorem trace_blinnMatrix2 (R r θ φ : ℝ) :
    (blinnMatrix2 R r θ φ).trace = 2 * R * Real.cos θ := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, blinnMatrix2, of_apply,
    cons_val_zero, cons_val_one, cons_val_fin_one]
  ring

/-- Exact determinant identity $\det(\mathcal{M}(R, r, \theta, \phi)) = R^2 - r^2$. -/
@[simp]
theorem det_blinnMatrix2 (R r θ φ : ℝ) :
    (blinnMatrix2 R r θ φ).det = R ^ 2 - r ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [blinnMatrix2, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
  have hθ := Real.cos_sq_add_sin_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  linear_combination R ^ 2 * hθ - r ^ 2 * hφ

/-- **Hurwitz characterization of `Matrix.blinnMatrix2`**: `blinnMatrix2 R r θ φ` is Hurwitz stable
if and only if `R * Real.cos θ < 0` and `r ^ 2 < R ^ 2`. -/
theorem isHurwitzStable_blinnMatrix2_iff (R r θ φ : ℝ) :
    (blinnMatrix2 R r θ φ).IsHurwitzStable ↔ R * Real.cos θ < 0 ∧ r ^ 2 < R ^ 2 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_blinnMatrix2, det_blinnMatrix2]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Surjectivity of `Matrix.blinnMatrix2` onto $2 \times 2$ Hurwitz matrices**: every Hurwitz
matrix `M : Matrix (Fin 2) (Fin 2) ℝ` equals `blinnMatrix2 R r θ φ` for parameters satisfying
`R < 0`, `|r| < |R|`, `θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)`, and `0 ≤ r`. -/
theorem exists_blinnMatrix2_of_isHurwitzStable {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHurwitzStable) :
    ∃ R r θ φ : ℝ,
      R < 0 ∧ |r| < |R| ∧ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ 0 ≤ r ∧
      blinnMatrix2 R r θ φ = M := by
  obtain ⟨htr, hdet⟩ := (Matrix.isHurwitzStable_fin_two_iff M).mp hM
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  let u := (M 0 0 + M 1 1) / 2
  let v := (M 0 1 - M 1 0) / 2
  let p := (M 0 0 - M 1 1) / 2
  let q := (M 0 1 + M 1 0) / 2
  have hu_neg : u < 0 := by dsimp [u]; linarith
  have hR_pos_sq : 0 < u ^ 2 + v ^ 2 := by nlinarith
  let R := -Real.sqrt (u ^ 2 + v ^ 2)
  let r := Real.sqrt (p ^ 2 + q ^ 2)
  let θ := Real.arctan (v / u)
  have hR_neg : R < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr hR_pos_sq)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = u ^ 2 + v ^ 2 := by
    dsimp [R]; rw [neg_sq, Real.sq_sqrt (by positivity)]
  have hr_sq : r ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_sq : R ^ 2 - r ^ 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [hR_sq, hr_sq]; dsimp [u, v, p, q]; ring
  have habs_lt : |r| < |R| := by
    rw [← sq_lt_sq]
    linarith
  have hθ_mem : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan (v / u)], Real.arctan_lt_pi_div_two _⟩
  have hcosθ : R * Real.cos θ = u := by
    dsimp [R, θ]
    rw [Real.cos_arctan]
    have h1 : 1 + (v / u) ^ 2 = (u ^ 2 + v ^ 2) / u ^ 2 := by
      field_simp [hu_neg.ne]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_neg hu_neg]
    field_simp [hu_neg.ne, (Real.sqrt_pos.mpr hR_pos_sq).ne']
  have hsinθ : R * Real.sin θ = v := by
    dsimp [R, θ]
    rw [Real.sin_arctan]
    have h1 : 1 + (v / u) ^ 2 = (u ^ 2 + v ^ 2) / u ^ 2 := by
      field_simp [hu_neg.ne]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_neg hu_neg]
    field_simp [hu_neg.ne, (Real.sqrt_pos.mpr hR_pos_sq).ne']
  have hex_φ : ∃ φ : ℝ, r * Real.cos φ = p ∧ r * Real.sin φ = q := by
    by_cases hp0 : p = 0
    · by_cases hq_nn : 0 ≤ q
      · refine ⟨Real.pi / 2, ?_, ?_⟩
        · simp [hp0]
        · simp [r, hp0, Real.sqrt_sq hq_nn]
      · push Not at hq_nn
        refine ⟨-(Real.pi / 2), ?_, ?_⟩
        · simp [hp0]
        · simp [r, hp0, Real.sqrt_sq_eq_abs, abs_of_neg hq_nn]
    · let φ₀ := Real.arctan (q / p)
      have h1 : 1 + (q / p) ^ 2 = (p ^ 2 + q ^ 2) / p ^ 2 := by field_simp [hp0]
      by_cases hp_pos : 0 < p
      · refine ⟨φ₀, ?_, ?_⟩
        · dsimp [r, φ₀]
          rw [Real.cos_arctan, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hp_pos.le]
          have hsqp : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 :=
            (Real.sqrt_pos.mpr (by nlinarith)).ne'
          field_simp [hp0, hsqp]
        · dsimp [r, φ₀]
          rw [Real.sin_arctan, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hp_pos.le]
          have hsqp : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 :=
            (Real.sqrt_pos.mpr (by nlinarith)).ne'
          field_simp [hp0, hsqp]
      · have hp_neg : p < 0 := lt_of_le_of_ne (not_lt.mp hp_pos) hp0
        refine ⟨φ₀ + Real.pi, ?_, ?_⟩
        · dsimp [r, φ₀]
          rw [Real.cos_add_pi, Real.cos_arctan, h1, Real.sqrt_div (by positivity),
            Real.sqrt_sq_eq_abs, abs_of_neg hp_neg]
          have hsqp : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 :=
            (Real.sqrt_pos.mpr (by nlinarith)).ne'
          field_simp [hp0, hsqp]
        · dsimp [r, φ₀]
          rw [Real.sin_add_pi, Real.sin_arctan, h1, Real.sqrt_div (by positivity),
            Real.sqrt_sq_eq_abs, abs_of_neg hp_neg]
          have hsqp : Real.sqrt (p ^ 2 + q ^ 2) ≠ 0 :=
            (Real.sqrt_pos.mpr (by nlinarith)).ne'
          field_simp [hp0, hsqp]
  obtain ⟨φ, hcosφ, hsinφ⟩ := hex_φ
  refine ⟨R, r, θ, φ, hR_neg, habs_lt, hθ_mem, hr_nn, ?_⟩
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    simp only [blinnMatrix2, of_apply, cons_val_zero, cons_val_one] <;>
    (dsimp [u, v, p, q] at hcosθ hsinθ hcosφ hsinφ; linarith)

end BlinnPlanar

/-! ### 4. Closed-Form Rational Planar Lyapunov Matrix -/

section PlanarLyapunov

/-- **Closed-form rational $2 \times 2$ Lyapunov solver**: for any $2 \times 2$ real matrix `M`,
`hurwitzLyapunov2 M` is given by
$$P(M) = \frac{1}{-2\,\mathrm{Tr}(M)\det(M)}
  \bigl(\det(M) I_2 + (M - \mathrm{Tr}(M) I_2)^{\mathsf{T}} (M - \mathrm{Tr}(M) I_2)\bigr).$$ -/
def hurwitzLyapunov2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((-2 * M.trace * M.det)⁻¹) •
    (M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)))

/-- Definitional expansion of `Matrix.hurwitzLyapunov2`. -/
theorem hurwitzLyapunov2_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    hurwitzLyapunov2 M =
      ((-2 * M.trace * M.det)⁻¹) •
        (M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
            (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by rfl

/-- Symmetry `(hurwitzLyapunov2 M)ᵀ = hurwitzLyapunov2 M`. -/
theorem isSymm_hurwitzLyapunov2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (hurwitzLyapunov2 M).IsSymm := by
  rw [Matrix.IsSymm, hurwitzLyapunov2_def, transpose_smul, transpose_add, transpose_smul,
    transpose_one, transpose_mul, transpose_transpose]

/-- **Exact planar Lyapunov identity**: whenever `M.trace ≠ 0` and `M.det ≠ 0` (in particular, for
every $2 \times 2$ Hurwitz matrix `M`), `Mᵀ * hurwitzLyapunov2 M + hurwitzLyapunov2 M * M = -1`. -/
theorem lyapunov_eq_neg_one_hurwitzLyapunov2 {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M.trace ≠ 0) (hdet : M.det ≠ 0) :
    Mᵀ * hurwitzLyapunov2 M + hurwitzLyapunov2 M * M = -1 := by
  have hden : -2 * M.trace * M.det ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) htr) hdet
  let K : Matrix (Fin 2) (Fin 2) ℝ :=
    M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hpoly : Mᵀ * K + K * M = (-2 * M.trace * M.det) • (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      simp only [K, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.neg_apply, smul_eq_mul, ↓reduceIte, Fin.isValue,
        one_ne_zero, zero_ne_one] <;>
      ring
  rw [hurwitzLyapunov2_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  change (-2 * M.trace * M.det)⁻¹ • (Mᵀ * K + K * M) = -1
  rw [hpoly, inv_smul_smul₀ hden]

/-- **Uniform quadratic lower bound for `Matrix.hurwitzLyapunov2`**: for any Hurwitz matrix
`M : Matrix (Fin 2) (Fin 2) ℝ` and any vector `v : Fin 2 → ℝ`,
`(-2 * M.trace)⁻¹ * (v 0 ^ 2 + v 1 ^ 2) ≤ dotProduct v (hurwitzLyapunov2 M *ᵥ v)`. -/
theorem quadForm_hurwitzLyapunov2_ge {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHurwitzStable) (v : Fin 2 → ℝ) :
    (-2 * M.trace)⁻¹ * (v 0 ^ 2 + v 1 ^ 2) ≤ dotProduct v (hurwitzLyapunov2 M *ᵥ v) := by
  obtain ⟨htr, hdet⟩ := (Matrix.isHurwitzStable_fin_two_iff M).mp hM
  let N := M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hden_pos : 0 < -2 * M.trace * M.det := by nlinarith
  have htr_pos : 0 < -2 * M.trace := by linarith
  have hquad : dotProduct v (hurwitzLyapunov2 M *ᵥ v) =
      (-2 * M.trace * M.det)⁻¹ *
        (M.det * (v 0 ^ 2 + v 1 ^ 2) + ((N *ᵥ v) 0 ^ 2 + (N *ᵥ v) 1 ^ 2)) := by
    simp only [hurwitzLyapunov2_def, N, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
    ring
  rw [hquad]
  have hsq_nn : 0 ≤ (N *ᵥ v) 0 ^ 2 + (N *ᵥ v) 1 ^ 2 := by positivity
  have hle : M.det * (v 0 ^ 2 + v 1 ^ 2) ≤
      M.det * (v 0 ^ 2 + v 1 ^ 2) + ((N *ᵥ v) 0 ^ 2 + (N *ᵥ v) 1 ^ 2) := by linarith
  calc (-2 * M.trace)⁻¹ * (v 0 ^ 2 + v 1 ^ 2)
    _ = (-2 * M.trace * M.det)⁻¹ * (M.det * (v 0 ^ 2 + v 1 ^ 2)) := by
      field_simp [htr_pos.ne', hdet.ne']
    _ ≤ (-2 * M.trace * M.det)⁻¹ *
          (M.det * (v 0 ^ 2 + v 1 ^ 2) + ((N *ᵥ v) 0 ^ 2 + (N *ᵥ v) 1 ^ 2)) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hden_pos.le)

/-- **Quadratic upper bound for `Matrix.hurwitzLyapunov2`**: for any Hurwitz matrix
`M : Matrix (Fin 2) (Fin 2) ℝ` and any vector `v : Fin 2 → ℝ`,
`dotProduct v (hurwitzLyapunov2 M *ᵥ v) ≤
  ((-2 * M.trace * M.det)⁻¹ * (M.det + 2 * (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2))) *
  (v 0 ^ 2 + v 1 ^ 2)`. -/
theorem quadForm_hurwitzLyapunov2_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHurwitzStable) (v : Fin 2 → ℝ) :
    dotProduct v (hurwitzLyapunov2 M *ᵥ v) ≤
      ((-2 * M.trace * M.det)⁻¹ *
        (M.det + 2 * (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2))) *
        (v 0 ^ 2 + v 1 ^ 2) := by
  obtain ⟨htr, hdet⟩ := (Matrix.isHurwitzStable_fin_two_iff M).mp hM
  let N := M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hden_pos : 0 < -2 * M.trace * M.det := by nlinarith
  have hquad : dotProduct v (hurwitzLyapunov2 M *ᵥ v) =
      (-2 * M.trace * M.det)⁻¹ *
        (M.det * (v 0 ^ 2 + v 1 ^ 2) + ((N *ᵥ v) 0 ^ 2 + (N *ᵥ v) 1 ^ 2)) := by
    simp only [hurwitzLyapunov2_def, N, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
    ring
  rw [hquad]
  have hN_bound : (N *ᵥ v) 0 ^ 2 + (N *ᵥ v) 1 ^ 2 ≤
      2 * (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    have hN0 : (N *ᵥ v) 0 = -M 1 1 * v 0 + M 0 1 * v 1 := by
      simp only [N, Matrix.trace_fin_two, mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, zero_ne_one]
      ring
    have hN1 : (N *ᵥ v) 1 = M 1 0 * v 0 - M 0 0 * v 1 := by
      simp only [N, Matrix.trace_fin_two, mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, one_ne_zero]
      ring
    rw [hN0, hN1]
    nlinarith [sq_nonneg (M 1 1 * v 1 + M 0 1 * v 0), sq_nonneg (M 1 0 * v 1 + M 0 0 * v 0)]
  calc (-2 * M.trace * M.det)⁻¹ *
        (M.det * (v 0 ^ 2 + v 1 ^ 2) + ((N *ᵥ v) 0 ^ 2 + (N *ᵥ v) 1 ^ 2))
    _ ≤ (-2 * M.trace * M.det)⁻¹ *
          (M.det * (v 0 ^ 2 + v 1 ^ 2) +
            2 * (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden_pos.le)
    _ = ((-2 * M.trace * M.det)⁻¹ *
          (M.det + 2 * (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2))) *
          (v 0 ^ 2 + v 1 ^ 2) := by ring

end PlanarLyapunov

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete $3 \times 3$ Hurwitz canonical real Schur witness with non-real complex conjugate
eigenvalues $-1 \pm i$ in the leading $2 \times 2$ block and real eigenvalue $-2$ in the trailing
$1 \times 1$ block. -/
theorem exists_isCanonicalRealSchurForm_fin_three_witness :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
      T.IsCanonicalRealSchurForm ∧ T.IsHurwitzStable ∧ ¬ T.BlockTriangular id := by
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-1, 1, 3], ![-1, -1, 4], ![0, 0, -2]]
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j hlt
    rw [Fin.lt_def, schurPairBlock_val, schurPairBlock_val] at hlt
    fin_cases i <;> fin_cases j <;> simp [T] at hlt ⊢
  · rw [Matrix.isHurwitzStable_fin_three_iff_entries]
    simp only [T, Matrix.trace_fin_three, Matrix.det_fin_three, of_apply, cons_val_zero,
      cons_val_one, cons_val]
    norm_num
  · intro hup
    have h10 : T 1 0 = 0 := hup (by decide : (0 : Fin 3) < 1)
    simp [T] at h10

/-- Boundary-sharpness witness for `Matrix.blinnMatrix2`: when equality `|R| = |r|` is allowed
(`R = -1 < 0`, `r = 1`, `θ = 0`, `φ = 0`), `blinnMatrix2 (-1) 1 0 0` has determinant `0` and is
not Hurwitz stable. -/
theorem not_isHurwitzStable_blinnMatrix2_boundary_counterexample :
    (|(-1 : ℝ)| = |(1 : ℝ)|) ∧ (-1 : ℝ) < 0 ∧
      (0 : ℝ) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      (blinnMatrix2 (-1) 1 0 0).det = 0 ∧
      ¬ (blinnMatrix2 (-1) 1 0 0).IsHurwitzStable := by
  refine ⟨by norm_num, by norm_num, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ?_, ?_⟩
  · rw [det_blinnMatrix2]; norm_num
  · rw [isHurwitzStable_blinnMatrix2_iff]
    intro ⟨_, hlt⟩
    norm_num at hlt

end Witnesses

end Matrix
