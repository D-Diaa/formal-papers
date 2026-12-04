module

public import PaperLib.Geometry.Hyperbolic.Simplex.Divergence
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# The Three-Dimensional Hyperbolic Schläfli Differential Volume Formula

This module proves the three-dimensional hyperbolic Schläfli differential volume formula for the
projective simplex volume integral `projSimplexVolume` of a `4 × 4` symmetric edge matrix `E(s)`
via the double-Euler-divergence method (avoiding `3 × 3` matrix inversion).

Given `E : ℝ → Matrix (Fin 4) (Fin 4) ℝ` differentiable at `s₀` with symmetric derivative `dE`,
such that `E s₀` is symmetric, unit-diagonal (`E s₀ i i = 1`), has `(E s₀).det < 0`, positive
diagonal cofactors `0 < (E s₀).cofactor i i`, and off-diagonal entries `1 < E s₀ i j` (`i ≠ j`),
we prove:
$$
  \frac{d}{ds}\Big|_{s = s_0} \mathrm{projSimplexVolume}(E(s))
  = -\frac{1}{2} \sum_{0 \le i < j \le 3}
    \mathrm{arcosh}\bigl(E(s_0)_{a, b}\bigr) \, \theta'_{ij}(s_0),
$$
where `{a, b} = {0, 1, 2, 3} \ {i, j}` is the edge opposite to faces `(i, j)` and
`θ_{ij}(s) = matrixFaceAngle (E s) i j = arccos (-c_{ij} / √(c_{ii} c_{jj}))`.
Pointwise differentiability at `s₀` suffices (via uniform difference-quotient bounds on the compact
simplex `stdSimplexSet 3`), and neither `(E s).IsSymm` away from `s₀` nor `dE i i = 0` is required.

## Main declarations

* `matrixFaceAngle`, `matrixFaceAngle_def`, `matrixFaceAngle_comm`, `matrixFaceAngle_self_of_pos`,
  `jacobi_cofactor_pair_eq`, `neg_cofactor_div_sqrt_mem_Ioo`,
  `neg_cofactor_div_sqrt_mem_Ioo_of_off`, `cos_matrixFaceAngle`, `sin_matrixFaceAngle`,
  `matrixFaceAngle_mem_Ioo`: matrix-level dihedral angle API and Jacobi bounds.
* `hasDerivAt_matrixFaceAngle`: explicit `HasDerivAt` formula for `s ↦ matrixFaceAngle (E s) i j`.
* `hasDerivAt_projSimplexVolume`, `hasDerivAt_projSimplexVolume_deriv`, `deriv_projSimplexVolume`,
  `hasDerivAt_projSimplexVolume_of_isSymm`, `hasDerivAt_projSimplexVolume_unitDiagSymm4`:
  the 3D hyperbolic Schläfli differential volume formula.
* `hasDerivAt_projSimplexVolume_single_angle`,
  `hasDerivAt_projSimplexVolume_single_angle_two_three`: one-angle (Sforza-type) corollaries.
* `hasDerivAt_projSimplexVolume_regular`, `hasDerivAt_projSimplexVolume_regular_cosh`,
  `hasDerivAt_projSimplexVolume_regular_two`: regular hyperbolic tetrahedron witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace TauCeti.Hyperboloid

/-! ### 1. Matrix-level dihedral angle API -/

/-- The matrix-level dihedral angle between faces `i` and `j` of a `4 × 4` edge matrix `E`:
`arccos (-(E.cofactor i j) / √(E.cofactor i i * E.cofactor j j))`. -/
noncomputable def matrixFaceAngle (E : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) : ℝ :=
  Real.arccos (-(E.cofactor i j) / Real.sqrt (E.cofactor i i * E.cofactor j j))

/-- Definitional equation for `matrixFaceAngle`. -/
theorem matrixFaceAngle_def (E : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    matrixFaceAngle E i j =
      Real.arccos (-(E.cofactor i j) / Real.sqrt (E.cofactor i i * E.cofactor j j)) := by rfl

/-- For a symmetric `4 × 4` matrix `E`, `matrixFaceAngle E i j` is symmetric in `i` and `j`. -/
theorem matrixFaceAngle_comm {E : Matrix (Fin 4) (Fin 4) ℝ} (hSymm : E.IsSymm) (i j : Fin 4) :
    matrixFaceAngle E i j = matrixFaceAngle E j i := by
  rw [matrixFaceAngle_def, matrixFaceAngle_def, hSymm.cofactor_apply j i, mul_comm]

/-- When the diagonal cofactor `E.cofactor i i` is positive, `matrixFaceAngle E i i = π`. -/
theorem matrixFaceAngle_self_of_pos {E : Matrix (Fin 4) (Fin 4) ℝ} {i : Fin 4}
    (hc : 0 < E.cofactor i i) : matrixFaceAngle E i i = Real.pi := by
  rw [matrixFaceAngle_def, Real.sqrt_mul_self hc.le, neg_div_self hc.ne', Real.arccos_neg_one]

private lemma fin4_compl_lt_cases {i j a b : Fin 4} (hij : i < j) (hab : a < b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    (i = 0 ∧ j = 1 ∧ a = 2 ∧ b = 3) ∨ (i = 0 ∧ j = 2 ∧ a = 1 ∧ b = 3) ∨
    (i = 0 ∧ j = 3 ∧ a = 1 ∧ b = 2) ∨ (i = 1 ∧ j = 2 ∧ a = 0 ∧ b = 3) ∨
    (i = 1 ∧ j = 3 ∧ a = 0 ∧ b = 2) ∨ (i = 2 ∧ j = 3 ∧ a = 0 ∧ b = 1) := by
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    fin_cases a <;> (try exact absurd rfl hai) <;> (try exact absurd rfl haj) <;>
    fin_cases b <;> (first | exact absurd hab (by decide) | exact absurd rfl hbi
                           | exact absurd rfl hbj | simp)

private lemma exists_compl_pair {i j : Fin 4} (hij : i ≠ j) :
    ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact ⟨2, 3, by decide⟩ | exact ⟨1, 3, by decide⟩
          | exact ⟨1, 2, by decide⟩ | exact ⟨0, 3, by decide⟩ | exact ⟨0, 2, by decide⟩
          | exact ⟨0, 1, by decide⟩

section MatrixAngleBounds
variable {E : Matrix (Fin 4) (Fin 4) ℝ}
  (hSymm : E.IsSymm) (hDiag : ∀ k : Fin 4, E k k = 1)
include hSymm hDiag

private lemma jacobi_cofactor_pair_lt {i j a b : Fin 4} (hij : i < j) (hab : a < b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    E.cofactor i i * E.cofactor j j - E.cofactor i j ^ 2 = E.det * (1 - E a b ^ 2) := by
  have hE := Matrix.eq_unitDiagSymm4_of_isSymm hSymm hDiag
  rcases fin4_compl_lt_cases hij hab hai haj hbi hbj with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rw [hE]
  · exact Matrix.jacobi_unitDiagSymm4_zero_one ..
  · exact Matrix.jacobi_unitDiagSymm4_zero_two ..
  · exact Matrix.jacobi_unitDiagSymm4_zero_three ..
  · exact Matrix.jacobi_unitDiagSymm4_one_two ..
  · exact Matrix.jacobi_unitDiagSymm4_one_three ..
  · exact Matrix.jacobi_unitDiagSymm4_two_three ..

/-- Jacobi `2 × 2` diagonal-pair cofactor identity on any symmetric unit-diagonal `4 × 4` matrix:
if `{a, b} = {0, 1, 2, 3} \ {i, j}` with `i ≠ j` and `a ≠ b`, then
`cᵢᵢ cⱼⱼ - cᵢⱼ² = det E * (1 - E a b ^ 2)`. -/
theorem jacobi_cofactor_pair_eq {i j a b : Fin 4} (hij : i ≠ j) (hab : a ≠ b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    E.cofactor i i * E.cofactor j j - E.cofactor i j ^ 2 = E.det * (1 - E a b ^ 2) := by
  rcases lt_or_gt_of_ne hij with hij' | hij' <;> rcases lt_or_gt_of_ne hab with hab' | hab'
  · exact jacobi_cofactor_pair_lt hSymm hDiag hij' hab' hai haj hbi hbj
  · rw [← hSymm.apply a b]
    exact jacobi_cofactor_pair_lt hSymm hDiag hij' hab' hbi hbj hai haj
  · rw [mul_comm (E.cofactor i i), ← hSymm.cofactor_apply i j]
    exact jacobi_cofactor_pair_lt hSymm hDiag hij' hab' haj hai hbj hbi
  · rw [mul_comm (E.cofactor i i), ← hSymm.cofactor_apply i j, ← hSymm.apply a b]
    exact jacobi_cofactor_pair_lt hSymm hDiag hij' hab' hbj hbi haj hai

variable (hDet : E.det < 0) (hCof : ∀ k : Fin 4, 0 < E.cofactor k k)
include hDet hCof

/-- The normalized cofactor quotient `-cᵢⱼ / √(cᵢᵢ cⱼⱼ)` lies strictly in `(-1, 1)` when `E` is
symmetric, unit-diagonal, `det E < 0`, diagonal cofactors are positive, and `1 < E a b`. -/
theorem neg_cofactor_div_sqrt_mem_Ioo {i j a b : Fin 4} (hij : i ≠ j) (hab : a ≠ b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hEdge : 1 < E a b) :
    -(E.cofactor i j) / Real.sqrt (E.cofactor i i * E.cofactor j j) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hprod : 0 < E.cofactor i i * E.cofactor j j := mul_pos (hCof i) (hCof j)
  have hjac := jacobi_cofactor_pair_eq hSymm hDiag hij hab hai haj hbi hbj
  have hpos : 0 < E.det * (1 - E a b ^ 2) := mul_pos_of_neg_of_neg hDet (by nlinarith)
  have hsq : (-(E.cofactor i j) / Real.sqrt (E.cofactor i i * E.cofactor j j)) ^ 2 < 1 := by
    rw [div_pow, neg_sq, Real.sq_sqrt hprod.le, div_lt_one hprod]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Sine of `matrixFaceAngle E i j` in terms of `det E` and the opposite edge entry `E a b`. -/
theorem sin_matrixFaceAngle {i j a b : Fin 4} (hij : i ≠ j) (hab : a ≠ b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hEdge : 1 < E a b) :
    Real.sin (matrixFaceAngle E i j) =
      Real.sqrt (-E.det * (E a b ^ 2 - 1)) / Real.sqrt (E.cofactor i i * E.cofactor j j) := by
  have hprod : 0 < E.cofactor i i * E.cofactor j j := mul_pos (hCof i) (hCof j)
  rw [matrixFaceAngle_def, Real.sin_arccos, div_pow, neg_sq, Real.sq_sqrt hprod.le,
    one_sub_div hprod.ne', jacobi_cofactor_pair_eq hSymm hDiag hij hab hai haj hbi hbj,
    show E.det * (1 - E a b ^ 2) = -E.det * (E a b ^ 2 - 1) by ring,
    Real.sqrt_div (mul_nonneg (by linarith) (by nlinarith))]

variable (hOff : ∀ r c : Fin 4, r ≠ c → 1 < E r c)
include hOff

/-- Variant of `neg_cofactor_div_sqrt_mem_Ioo` assuming `1 < E r c` for all off-diagonal pairs. -/
theorem neg_cofactor_div_sqrt_mem_Ioo_of_off {i j : Fin 4} (hij : i ≠ j) :
    -(E.cofactor i j) / Real.sqrt (E.cofactor i i * E.cofactor j j) ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := exists_compl_pair hij
  exact neg_cofactor_div_sqrt_mem_Ioo hSymm hDiag hDet hCof hij hab hai haj hbi hbj (hOff a b hab)

/-- Cosine of `matrixFaceAngle E i j`. -/
theorem cos_matrixFaceAngle {i j : Fin 4} (hij : i ≠ j) :
    Real.cos (matrixFaceAngle E i j) =
      -(E.cofactor i j) / Real.sqrt (E.cofactor i i * E.cofactor j j) := by
  have hmem := neg_cofactor_div_sqrt_mem_Ioo_of_off hSymm hDiag hDet hCof hOff hij
  rw [matrixFaceAngle_def, Real.cos_arccos hmem.1.le hmem.2.le]

/-- Every dihedral angle `matrixFaceAngle E i j` (`i ≠ j`) lies strictly in `(0, π)`. -/
theorem matrixFaceAngle_mem_Ioo {i j : Fin 4} (hij : i ≠ j) :
    matrixFaceAngle E i j ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hmem := neg_cofactor_div_sqrt_mem_Ioo_of_off hSymm hDiag hDet hCof hOff hij
  rw [matrixFaceAngle_def]; exact ⟨Real.arccos_pos.mpr hmem.2, Real.arccos_lt_pi.mpr hmem.1⟩

end MatrixAngleBounds

/-! ### 2. Matrix calculus and dihedral angle derivative -/

private lemma hasDerivAt_det {n : Type*} [Fintype n] [DecidableEq n]
    {E : ℝ → Matrix n n ℝ} {dE : Matrix n n ℝ} {s₀ : ℝ}
    (hDeriv : ∀ i j, HasDerivAt (fun s ↦ E s i j) (dE i j) s₀) :
    HasDerivAt (fun s ↦ (E s).det) (((E s₀).adjugate * dE).trace) s₀ := by
  have hsmul : ∀ (σ : Equiv.Perm n) (x : ℝ),
      Equiv.Perm.sign σ • x = ((Equiv.Perm.sign σ : ℤ) : ℝ) * x := fun σ x ↦ by
    rw [Units.smul_def, zsmul_eq_mul]
  rw [show (fun s ↦ (E s).det) =
      fun s ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, E s (σ i) i from
    funext fun s ↦ by rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun σ _ ↦ hsmul σ _]
  have hd : ∀ σ : Equiv.Perm n,
      HasDerivAt (fun s ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : n, E s (σ i) i)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ k : n, (∏ i ∈ Finset.univ.erase k, E s₀ (σ i) i) * dE (σ k) k) s₀ := fun σ ↦
    ((HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i s ↦ E s (σ i) i)
      (f' := fun i ↦ dE (σ i) i) (fun i _ ↦ hDeriv (σ i) i)).const_mul _).congr_deriv
      (by simp [smul_eq_mul])
  refine (HasDerivAt.fun_sum fun σ _ ↦ hd σ).congr_deriv ?_
  rw [← Matrix.sum_det_updateCol_eq_trace_adjugate_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hsmul]; congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ ((E s₀).updateCol k fun r ↦ dE r k) (σ i) i) (Finset.mem_univ k),
    mul_comm (∏ i ∈ Finset.univ.erase k, E s₀ (σ i) i)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

private lemma differentiableAt_cofactor_entry {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {dE : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (hDeriv : ∀ r c, HasDerivAt (fun s ↦ E s r c) (dE r c) s₀) (i j : Fin 4) :
    DifferentiableAt ℝ (fun s ↦ (E s).cofactor i j) s₀ := by
  rw [show (fun s ↦ (E s).cofactor i j) =
      fun s ↦ (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * ((E s).submatrix i.succAbove j.succAbove).det from
    funext fun s ↦ Matrix.cofactor_eq_sign_mul_minor_det (E s) i j]
  exact ((hasDerivAt_det (E := fun s ↦ (E s).submatrix i.succAbove j.succAbove)
    (dE := dE.submatrix i.succAbove j.succAbove)
    (fun r c ↦ hDeriv (i.succAbove r) (j.succAbove c))).const_mul _).differentiableAt

private lemma hasDerivAt_inv_apply {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {dE : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (hDeriv : ∀ r c, HasDerivAt (fun s ↦ E s r c) (dE r c) s₀)
    (hDet : (E s₀).det ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun s ↦ (E s)⁻¹ i j) (-((E s₀)⁻¹ * dE * (E s₀)⁻¹) i j) s₀ := by
  have hdDet := hasDerivAt_det hDeriv
  have hEvDet : ∀ᶠ s in 𝓝 s₀, (E s).det ≠ 0 := hdDet.continuousAt.eventually_ne hDet
  have hDiffInv : ∀ r c : Fin 4, DifferentiableAt ℝ (fun s ↦ (E s)⁻¹ r c) s₀ := fun r c ↦ by
    rw [show (fun s ↦ (E s)⁻¹ r c) = fun s ↦ ((E s).det)⁻¹ * (E s).cofactor c r from
      funext fun s ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv', Matrix.cofactor_apply]]
    exact (hdDet.differentiableAt.inv hDet).mul (differentiableAt_cofactor_entry hDeriv c r)
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun r c ↦ deriv (fun s ↦ (E s)⁻¹ r c) s₀
  have hDerivInv : ∀ r c, HasDerivAt (fun s ↦ (E s)⁻¹ r c) (M r c) s₀ := fun r c ↦
    (hDiffInv r c).hasDerivAt
  have hProdZero : dE * (E s₀)⁻¹ + E s₀ * M = 0 := by
    ext r c
    have hEv : (fun s ↦ ∑ k : Fin 4, E s r k * (E s)⁻¹ k c) =ᶠ[𝓝 s₀]
        fun _ ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) r c := by
      filter_upwards [hEvDet] with s hs
      have hmul := Matrix.mul_nonsing_inv (E s) (isUnit_iff_ne_zero.mpr hs)
      simpa [Matrix.mul_apply] using congrFun (congrFun hmul r) c
    have hd1 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hDeriv r k).mul (hDerivInv k c)
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using
      hd1.unique ((hasDerivAt_const s₀ _).congr_of_eventuallyEq hEv)
  have hM : M = -((E s₀)⁻¹ * dE * (E s₀)⁻¹) := by
    have h1 : (E s₀)⁻¹ * (dE * (E s₀)⁻¹ + E s₀ * M) = 0 := by rw [hProdZero, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (E s₀) (isUnit_iff_ne_zero.mpr hDet), Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  simpa [hM] using hDerivInv i j

private lemma isSymm_inv_of_isSymm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm) : A⁻¹.IsSymm := by
  rw [Matrix.inv_def]; ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hA.adjugate.apply i j]

private lemma isSymm_mul_mul_of_isSymm {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A * B * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hA.eq, hB.eq, Matrix.mul_assoc]

private lemma hasDerivAt_sqrt_neg_det {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {dE : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (hDeriv : ∀ r c, HasDerivAt (fun s ↦ E s r c) (dE r c) s₀) (hDet : (E s₀).det < 0) :
    HasDerivAt (fun s ↦ Real.sqrt |(E s).det|)
      (Real.sqrt (-(E s₀).det) * ((1 / 2 : ℝ) • ((E s₀)⁻¹ * dE)).trace) s₀ := by
  have hdDet := hasDerivAt_det hDeriv
  have hEvEq : (fun s ↦ Real.sqrt |(E s).det|) =ᶠ[𝓝 s₀] fun s ↦ Real.sqrt (-(E s).det) := by
    filter_upwards [hdDet.continuousAt.eventually (Iio_mem_nhds hDet)] with s hs; rw [abs_of_neg hs]
  have hNegPos : 0 < -(E s₀).det := neg_pos.mpr hDet
  refine ((hdDet.neg.sqrt hNegPos.ne').congr_of_eventuallyEq hEvEq).congr_deriv ?_
  have hadj : (E s₀).adjugate = (E s₀).det • (E s₀)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hDet.ne, one_smul]
  have hdet_eq : (E s₀).det = -(Real.sqrt (-(E s₀).det) ^ 2) := by
    linarith [Real.sq_sqrt hNegPos.le]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    hdet_eq]
  simp only [Pi.neg_apply]
  field_simp [(Real.sqrt_pos.mpr hNegPos).ne']
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring

/-- Explicit derivative formula for the dihedral angle `s ↦ matrixFaceAngle (E s) i j` at `s₀`,
in terms of `C = (E s₀)⁻¹` and `dC = -(C * dE * C)`. -/
theorem hasDerivAt_matrixFaceAngle
    {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {dE : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (hSymm : (E s₀).IsSymm) (hdESymm : dE.IsSymm) (hDiag : ∀ k : Fin 4, E s₀ k k = 1)
    (hDeriv : ∀ r c : Fin 4, HasDerivAt (fun s ↦ E s r c) (dE r c) s₀)
    (hDet : (E s₀).det < 0) (hCof : ∀ k : Fin 4, 0 < (E s₀).cofactor k k)
    {i j a b : Fin 4} (hij : i ≠ j) (hab : a ≠ b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hEdge : 1 < E s₀ a b) :
    HasDerivAt (fun s ↦ matrixFaceAngle (E s) i j)
      (-(Real.sqrt (-(E s₀).det) / (2 * Real.sqrt (E s₀ a b ^ 2 - 1))) *
        (2 * (-((E s₀)⁻¹ * dE * (E s₀)⁻¹)) i j -
          ((E s₀)⁻¹ i j / (E s₀)⁻¹ i i) * (-((E s₀)⁻¹ * dE * (E s₀)⁻¹)) i i -
          ((E s₀)⁻¹ i j / (E s₀)⁻¹ j j) * (-((E s₀)⁻¹ * dE * (E s₀)⁻¹)) j j)) s₀ := by
  set E₀ := E s₀; set C := E₀⁻¹; set dC := -(C * dE * C); set D₀ := -E₀.det
  have hD₀ : 0 < D₀ := neg_pos.mpr hDet
  have hC_symm : C.IsSymm := isSymm_inv_of_isSymm hSymm
  have hdC_symm : dC.IsSymm := (isSymm_mul_mul_of_isSymm hC_symm hdESymm).neg
  let P : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ -(E s)⁻¹
  have hP_entry : ∀ s, (E s).det < 0 → ∀ r c : Fin 4,
      P s c r = (-(E s).det)⁻¹ * (E s).cofactor r c := fun s hs r c ↦ by
    simp only [P, Matrix.neg_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv', Matrix.cofactor_apply]
    field_simp [hs.ne, neg_ne_zero.mpr hs.ne]
  have hPii_pos : 0 < P s₀ i i := by
    rw [hP_entry s₀ hDet i i]; exact mul_pos (inv_pos.mpr hD₀) (hCof i)
  have hPjj_pos : 0 < P s₀ j j := by
    rw [hP_entry s₀ hDet j j]; exact mul_pos (inv_pos.mpr hD₀) (hCof j)
  have hv_pos : 0 < P s₀ i i * P s₀ j j := mul_pos hPii_pos hPjj_pos
  let u : ℝ → ℝ := fun s ↦ P s j i / Real.sqrt (P s i i * P s j j)
  have hu_eq : ∀ s, (E s).det < 0 → 0 < (E s).cofactor i i → 0 < (E s).cofactor j j →
      -u s = -(E s).cofactor i j / Real.sqrt ((E s).cofactor i i * (E s).cofactor j j) := by
    intro s hs hci hcj; have hDs : 0 < -(E s).det := neg_pos.mpr hs
    simp only [u, hP_entry s hs]
    rw [show (-(E s).det)⁻¹ * (E s).cofactor i i * ((-(E s).det)⁻¹ * (E s).cofactor j j) =
        (-(E s).det)⁻¹ ^ 2 * ((E s).cofactor i i * (E s).cofactor j j) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hDs).le]
    field_simp [hs.ne, (inv_pos.mpr hDs).ne', (Real.sqrt_pos.mpr (mul_pos hci hcj)).ne']
  have hEvAngle : (fun s ↦ matrixFaceAngle (E s) i j) =ᶠ[𝓝 s₀] fun s ↦ Real.arccos (-u s) := by
    filter_upwards [(hasDerivAt_det hDeriv).continuousAt.eventually (Iio_mem_nhds hDet),
      (differentiableAt_cofactor_entry hDeriv i i).continuousAt.eventually (Ioi_mem_nhds (hCof i)),
      (differentiableAt_cofactor_entry hDeriv j j).continuousAt.eventually
        (Ioi_mem_nhds (hCof j))] with s hs hci hcj
    rw [matrixFaceAngle_def, hu_eq s hs hci hcj]
  have hdP : ∀ r c : Fin 4, HasDerivAt (fun s ↦ P s r c) (-dC r c) s₀ := fun r c ↦
    (hasDerivAt_inv_apply hDeriv hDet.ne r c).neg
  have hdu : HasDerivAt u
      ((2 * (-dC j i) - (P s₀ j i / P s₀ i i) * (-dC i i) -
          (P s₀ j i / P s₀ j j) * (-dC j j)) / (2 * Real.sqrt (P s₀ i i * P s₀ j j))) s₀ := by
    refine ((hdP j i).fun_div (((hdP i i).mul (hdP j j)).sqrt hv_pos.ne')
      (Real.sqrt_pos.mpr hv_pos).ne').congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp [(Real.sqrt_pos.mpr hv_pos).ne', hPii_pos.ne', hPjj_pos.ne']
    rw [Real.sq_sqrt hv_pos.le]; ring
  have hu₀_eq := hu_eq s₀ hDet (hCof i) (hCof j)
  have hu_mem := neg_cofactor_div_sqrt_mem_Ioo hSymm hDiag hDet hCof hij hab hai haj hbi hbj hEdge
  rw [← hu₀_eq] at hu_mem
  have hdComp := by
    simpa only [Function.comp_def] using!
      (Real.hasDerivAt_arccos hu_mem.1.ne' hu_mem.2.ne).comp s₀ hdu.neg
  refine (hdComp.congr_of_eventuallyEq hEvAngle).congr_deriv ?_
  have hprod_ne : E₀.cofactor i i * E₀.cofactor j j ≠ 0 := (mul_pos (hCof i) (hCof j)).ne'
  have h1_sub : 1 - (-u s₀) ^ 2 = (E₀ a b ^ 2 - 1) / (D₀ * (P s₀ i i * P s₀ j j)) := by
    rw [hu₀_eq, div_pow, neg_sq, Real.sq_sqrt (mul_pos (hCof i) (hCof j)).le,
      one_sub_div hprod_ne, jacobi_cofactor_pair_eq hSymm hDiag hij hab hai haj hbi hbj,
      hP_entry s₀ hDet i i, hP_entry s₀ hDet j j]
    field_simp [hD₀.ne', hprod_ne]; dsimp [D₀]; ring
  have hCii_ne : C i i ≠ 0 := by change -C i i > 0 at hPii_pos; linarith
  have hCjj_ne : C j j ≠ 0 := by change -C j j > 0 at hPjj_pos; linarith
  have hsr_v : Real.sqrt (C i i * C j j) ≠ 0 := by
    have : P s₀ i i * P s₀ j j = C i i * C j j := by change (-C i i) * (-C j j) = _; ring
    exact this ▸ (Real.sqrt_pos.mpr hv_pos).ne'
  rw [h1_sub, Real.sqrt_div (by nlinarith), Real.sqrt_mul hD₀.le, hdC_symm.apply i j,
    show P s₀ j i = -C i j by change -C j i = -C i j; rw [hC_symm.apply i j]]
  change -(1 / (Real.sqrt (E₀ a b ^ 2 - 1) / (Real.sqrt D₀ * Real.sqrt ((-C i i) * (-C j j))))) *
    -((2 * -dC i j - -C i j / -C i i * -dC i i - -C i j / -C j j * -dC j j) /
      (2 * Real.sqrt ((-C i i) * (-C j j)))) = _
  rw [neg_mul_neg]
  field_simp [(Real.sqrt_pos.mpr (by nlinarith : 0 < E₀ a b ^ 2 - 1)).ne',
    (Real.sqrt_pos.mpr hD₀).ne', hsr_v, hCii_ne, hCjj_ne]
  ring

/-! ### 3. Differentiating under the integral on `stdSimplexSet 3` -/

private noncomputable def matAbsSum (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, |M i j|

private lemma matAbsSum_nonneg (M : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ matAbsSum M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma tendsto_sum_fin4 {α : Type*} {l : Filter α} {f : Fin 4 → α → ℝ} {a : Fin 4 → ℝ}
    (hf : ∀ i : Fin 4, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i : Fin 4, f i x) l (𝓝 (∑ i : Fin 4, a i)) := by
  simp_rw [Fin.sum_univ_four]; exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma abs_simplexQuadForm_le (M : Matrix (Fin 4) (Fin 4) ℝ)
    {u : Fin 3 → ℝ} (hu : u ∈ stdSimplexSet 3) : |simplexQuadForm M u| ≤ matAbsSum M := by
  rw [simplexQuadForm_def, matAbsSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  have hi0 := baryCoord_nonneg_of_mem hu i; have hi1 := baryCoord_le_one_of_mem hu i
  have hj0 := baryCoord_nonneg_of_mem hu j; have hj1 := baryCoord_le_one_of_mem hu j
  rw [abs_mul, abs_mul, abs_of_nonneg hi0, abs_of_nonneg hj0]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi1 (abs_nonneg _)) hj0).trans
    (by rw [one_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hj1)

private lemma simplexQuadForm_sub (A B : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    simplexQuadForm A u - simplexQuadForm B u = simplexQuadForm (A - B) u := by
  simp only [simplexQuadForm_def, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma simplexQuadForm_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    c * simplexQuadForm A u = simplexQuadForm (c • A) u := by
  simp only [simplexQuadForm_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrableOn_inv_sq_quad (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hpos : ∀ u ∈ stdSimplexSet 3, 0 < simplexQuadForm A u) :
    IntegrableOn (fun u ↦ ((simplexQuadForm A u) ^ 2)⁻¹) (stdSimplexSet 3) volume :=
  (((continuous_simplexQuadForm A).continuousOn.pow 2).inv₀
    (fun u hu ↦ pow_ne_zero 2 (hpos u hu).ne')).integrableOn_compact (isCompact_stdSimplexSet 3)

private lemma integrableOn_deriv_quad (E₀ dE : Matrix (Fin 4) (Fin 4) ℝ)
    (hpos : ∀ u ∈ stdSimplexSet 3, 0 < simplexQuadForm E₀ u) :
    IntegrableOn (fun u ↦ -2 * simplexQuadForm dE u / (simplexQuadForm E₀ u) ^ 3)
      (stdSimplexSet 3) volume :=
  ((continuous_const.mul (continuous_simplexQuadForm dE)).continuousOn.div
    ((continuous_simplexQuadForm E₀).continuousOn.pow 3)
    (fun u hu ↦ pow_ne_zero 3 (hpos u hu).ne')).integrableOn_compact (isCompact_stdSimplexSet 3)

private lemma hasDerivAt_integral_inv_sq_quadForm
    {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {dE : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (hDeriv : ∀ i j : Fin 4, HasDerivAt (fun s ↦ E s i j) (dE i j) s₀)
    (hQ0 : ∀ u ∈ stdSimplexSet 3, 1 ≤ simplexQuadForm (E s₀) u) :
    HasDerivAt (fun s ↦ ∫ u in stdSimplexSet 3, ((simplexQuadForm (E s) u) ^ 2)⁻¹)
      (∫ u in stdSimplexSet 3,
        -2 * simplexQuadForm dE u / (simplexQuadForm (E s₀) u) ^ 3) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  set S := stdSimplexSet 3; set E₀ := E s₀; set M₀ := matAbsSum E₀; set Md := matAbsSum dE
  set L := ∫ u in S, -2 * simplexQuadForm dE u / (simplexQuadForm E₀ u) ^ 3
  have hδ₁_tend : Tendsto (fun s ↦ matAbsSum (E s - E₀)) (𝓝[≠] s₀) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin 4, ∑ _j : Fin 4, (0 : ℝ) by simp]
    refine tendsto_sum_fin4 fun i ↦ tendsto_sum_fin4 fun j ↦ ?_
    have hc : Tendsto (fun s ↦ E s i j) (𝓝[≠] s₀) (𝓝 (E₀ i j)) :=
      (hDeriv i j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [sub_self] using (hc.sub (tendsto_const_nhds (x := E₀ i j))).abs
  have hδ₂_tend : Tendsto (fun s ↦ matAbsSum ((s - s₀)⁻¹ • (E s - E₀) - dE)) (𝓝[≠] s₀) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin 4, ∑ _j : Fin 4, (0 : ℝ) by simp]
    refine tendsto_sum_fin4 fun i ↦ tendsto_sum_fin4 fun j ↦ ?_
    have hs : Tendsto (fun s ↦ (s - s₀)⁻¹ * (E s i j - E₀ i j)) (𝓝[≠] s₀) (𝓝 (dE i j)) := by
      have hfun : (fun s ↦ (s - s₀)⁻¹ * (E s i j - E₀ i j)) = slope (fun s ↦ E s i j) s₀ := by
        ext s; simp [slope_def_field, div_eq_inv_mul, E₀]
      rw [hfun]; exact hasDerivAt_iff_tendsto_slope.mp (hDeriv i j)
    simpa [sub_self] using (hs.sub (tendsto_const_nhds (x := dE i j))).abs
  have hInt0 := integrableOn_inv_sq_quad E₀ fun u hu ↦ by linarith [hQ0 u hu]
  have hIntL := integrableOn_deriv_quad E₀ dE fun u hu ↦ by linarith [hQ0 u hu]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun s ↦
      (4 * (2 * M₀ + 1 / 2) * matAbsSum ((s - s₀)⁻¹ • (E s - E₀) - dE) +
        4 * Md * (3 * M₀ + 1) * matAbsSum (E s - E₀)) * (volume S).toReal) ?_ ?_
  · filter_upwards [hδ₁_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with s hδ
    have hQs_ge : ∀ u ∈ S, (1 / 2 : ℝ) ≤ simplexQuadForm (E s) u := fun u hu ↦ by
      have habs : |simplexQuadForm (E s) u - simplexQuadForm E₀ u| ≤ matAbsSum (E s - E₀) := by
        rw [simplexQuadForm_sub]; exact abs_simplexQuadForm_le _ hu
      linarith [hQ0 u hu, (abs_le.mp habs).1]
    have hInts := integrableOn_inv_sq_quad (E s) fun u hu ↦ by linarith [hQs_ge u hu]
    have hDiffEq : slope (fun t ↦ ∫ u in S, ((simplexQuadForm (E t) u) ^ 2)⁻¹) s₀ s - L =
        ∫ u in S, ((s - s₀)⁻¹ *
          (((simplexQuadForm (E s) u) ^ 2)⁻¹ - ((simplexQuadForm E₀ u) ^ 2)⁻¹) -
          (-2 * simplexQuadForm dE u / (simplexQuadForm E₀ u) ^ 3)) := by
      rw [slope_def_field, div_eq_inv_mul, ← integral_sub hInts hInt0, ← integral_const_mul]
      exact (integral_sub ((hInts.sub hInt0).const_mul _) hIntL).symm
    rw [norm_norm, hDiffEq]
    refine (norm_setIntegral_le_of_norm_le_const (isCompact_stdSimplexSet 3).measure_lt_top
      (C := 4 * (2 * M₀ + 1 / 2) * matAbsSum ((s - s₀)⁻¹ • (E s - E₀) - dE) +
        4 * Md * (3 * M₀ + 1) * matAbsSum (E s - E₀)) fun u hu ↦ ?_).trans_eq
      (by simp [Measure.real, S])
    set a := simplexQuadForm (E s) u; set b := simplexQuadForm E₀ u
    set q := (s - s₀)⁻¹ * (a - b); set r := simplexQuadForm dE u
    have ha : (1 / 2 : ℝ) ≤ a := hQs_ge u hu; have hb : 1 ≤ b := hQ0 u hu
    have hb_le : b ≤ M₀ := (abs_le.mp (abs_simplexQuadForm_le E₀ hu)).2
    have ha_sub_b : |a - b| ≤ matAbsSum (E s - E₀) := by
      rw [simplexQuadForm_sub]; exact abs_simplexQuadForm_le _ hu
    have ha_le : a ≤ M₀ + 1 / 2 := by linarith [(abs_le.mp ha_sub_b).2]
    have hr_le : |r| ≤ Md := abs_simplexQuadForm_le dE hu
    have hqr : |r - q| ≤ matAbsSum ((s - s₀)⁻¹ • (E s - E₀) - dE) := by
      rw [abs_sub_comm, show q - r = simplexQuadForm ((s - s₀)⁻¹ • (E s - E₀) - dE) u by
        rw [← simplexQuadForm_sub, ← simplexQuadForm_smul, ← simplexQuadForm_sub]]
      exact abs_simplexQuadForm_le _ hu
    have halg : (s - s₀)⁻¹ * ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) - (-2 * r / b ^ 3) =
        (r - q) * (a + b) / (a ^ 2 * b ^ 2) + r * (a - b) * (2 * a + b) / (a ^ 2 * b ^ 3) := by
      field_simp [show a ≠ 0 by linarith, show b ≠ 0 by linarith]; simp only [q]; ring
    rw [halg, Real.norm_eq_abs]
    have ha2 : (1 / 4 : ℝ) ≤ a ^ 2 := by nlinarith
    have hb2 : (1 : ℝ) ≤ b ^ 2 := by nlinarith
    have hb3 : (1 : ℝ) ≤ b ^ 3 := by nlinarith
    have hden1 : (1 / 4 : ℝ) ≤ a ^ 2 * b ^ 2 := by nlinarith
    have hden2 : (1 / 4 : ℝ) ≤ a ^ 2 * b ^ 3 := by nlinarith
    have h1_nn := matAbsSum_nonneg ((s - s₀)⁻¹ • (E s - E₀) - dE)
    have h2_nn := matAbsSum_nonneg (E s - E₀)
    have hM₀ := matAbsSum_nonneg E₀; have hMd := matAbsSum_nonneg dE
    have hab1 : a + b ≤ 2 * M₀ + 1 / 2 := by linarith
    have hab2 : 2 * a + b ≤ 3 * M₀ + 1 := by linarith
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < a + b),
        abs_of_pos (by linarith : 0 < a ^ 2 * b ^ 2)]
      calc |r - q| * (a + b) / (a ^ 2 * b ^ 2)
          ≤ (matAbsSum ((s - s₀)⁻¹ • (E s - E₀) - dE) * (2 * M₀ + 1 / 2)) / (1 / 4) := by gcongr
        _ = 4 * (2 * M₀ + 1 / 2) * matAbsSum ((s - s₀)⁻¹ • (E s - E₀) - dE) := by ring
    · rw [abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * a + b),
        abs_of_pos (by linarith : 0 < a ^ 2 * b ^ 3)]
      calc |r| * |a - b| * (2 * a + b) / (a ^ 2 * b ^ 3)
          ≤ (Md * matAbsSum (E s - E₀) * (3 * M₀ + 1)) / (1 / 4) := by gcongr
        _ = 4 * Md * (3 * M₀ + 1) * matAbsSum (E s - E₀) := by ring
  · rw [show (0 : ℝ) = (4 * (2 * M₀ + 1 / 2) * 0 + 4 * Md * (3 * M₀ + 1) * 0) *
        (volume S).toReal by ring]
    exact ((tendsto_const_nhds.mul hδ₂_tend).add (tendsto_const_nhds.mul hδ₁_tend)).mul
      tendsto_const_nhds

private lemma hasDerivAt_projSimplexVolume_integral
    {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {dE : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
    (hDeriv : ∀ i j : Fin 4, HasDerivAt (fun s ↦ E s i j) (dE i j) s₀)
    (hDet : (E s₀).det < 0) (hQ0 : ∀ u ∈ stdSimplexSet 3, 1 ≤ simplexQuadForm (E s₀) u) :
    HasDerivAt (fun s ↦ projSimplexVolume (E s))
      (∫ u in stdSimplexSet 3,
        Real.sqrt (-(E s₀).det) *
          (((1 / 2 : ℝ) • ((E s₀)⁻¹ * dE)).trace / (simplexQuadForm (E s₀) u) ^ 2 -
            2 * simplexQuadForm dE u / (simplexQuadForm (E s₀) u) ^ 3)) s₀ := by
  rw [show (fun s ↦ projSimplexVolume (E s)) = fun s ↦ Real.sqrt |(E s).det| *
      ∫ u in stdSimplexSet 3, ((simplexQuadForm (E s) u) ^ 2)⁻¹ from
    funext fun s ↦ projSimplexVolume_three_eq (E s)]
  refine ((hasDerivAt_sqrt_neg_det hDeriv hDet).mul
    (hasDerivAt_integral_inv_sq_quadForm hDeriv hQ0)).congr_deriv ?_
  have hInt1 := integrableOn_inv_sq_quad (E s₀) fun u hu ↦ by linarith [hQ0 u hu]
  have hInt2 := integrableOn_deriv_quad (E s₀) dE fun u hu ↦ by linarith [hQ0 u hu]
  rw [abs_of_neg hDet, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hInt1.const_mul _) (hInt2.const_mul _)]
  exact setIntegral_congr_fun (measurableSet_stdSimplexSet 3) fun _ _ ↦ by ring

/-! ### 4. Double-Euler-divergence reduction -/

private noncomputable def cmatEntry (E₀ dE : Matrix (Fin 4) (Fin 4) ℝ) (r c : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * Real.sqrt (-E₀.det) *
    ((-(E₀⁻¹ * dE * E₀⁻¹)) r c - (E₀⁻¹ r c / E₀⁻¹ r r) * (-(E₀⁻¹ * dE * E₀⁻¹)) r r)

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {t : Set α}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_linForm {n : ℕ} (v : Fin (n + 1) → ℝ) (t : Set (Fin n → ℝ)) :
    ContinuousOn (fun u : Fin n → ℝ ↦ ∑ j : Fin (n + 1), v j * baryCoord u j) t :=
  continuousOn_sum _ fun j _ ↦
    continuousOn_const.mul ((continuous_apply j).comp (continuous_baryCoord n)).continuousOn

private lemma euler_sum_eq {n : ℕ} (b : Fin (n + 1) → ℝ) (hb : ∑ i, b i = 1)
    (F : Fin (n + 1) → ℝ) (dF : Fin (n + 1) → Fin (n + 1) → ℝ)
    (heuler : ∀ i, ∑ r, b r * dF r i = -(n : ℝ) * F i) :
    ∑ k : Fin n, (dF k.succ k.succ - dF 0 k.succ - (∑ i, F i) -
        b k.succ * ∑ i, (dF k.succ i - dF 0 i)) = ∑ i : Fin (n + 1), dF i i := by
  let S : ℝ := ∑ i, F i; let D : Fin (n + 1) → ℝ := fun r ↦ ∑ i, dF r i
  have hsplit : ∀ k : Fin n,
      dF k.succ k.succ - dF 0 k.succ - S - b k.succ * ∑ i, (dF k.succ i - dF 0 i) =
      dF k.succ k.succ - dF 0 k.succ - S - b k.succ * D k.succ + b k.succ * D 0 := fun k ↦ by
    simp only [D, Finset.sum_sub_distrib]; ring
  change ∑ k : Fin n, (dF k.succ k.succ - dF 0 k.succ - S -
    b k.succ * ∑ i, (dF k.succ i - dF 0 i)) = _
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin n, dF k.succ k.succ = (∑ i : Fin (n + 1), dF i i) - dF 0 0 := by
    rw [Fin.sum_univ_succ]; ring
  have h2 : ∑ k : Fin n, dF 0 k.succ = D 0 - dF 0 0 := by dsimp [D]; rw [Fin.sum_univ_succ]; ring
  have h3 : ∑ _k : Fin n, S = (n : ℝ) * S := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : ∑ k : Fin n, b k.succ * D k.succ = (∑ r : Fin (n + 1), b r * D r) - b 0 * D 0 := by
    rw [Fin.sum_univ_succ]; ring
  have h5 : ∑ k : Fin n, b k.succ * D 0 = (1 - b 0) * D 0 := by
    rw [← Finset.sum_mul, show ∑ k : Fin n, b k.succ = 1 - b 0 by linarith [Fin.sum_univ_succ b]]
  have h6 : ∑ r : Fin (n + 1), b r * D r = -(n : ℝ) * S := by
    simp only [D, S, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ heuler i
  rw [h1, h2, h3, h4, h5, h6]; ring

private lemma continuousOn_eulerDeriv {n : ℕ}
    {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {dF : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hF : ∀ i, ContinuousOn (fun u : Fin n → ℝ ↦ F (baryCoord u) i) (stdSimplexSet n))
    (hdF : ∀ r i, ContinuousOn (fun u : Fin n → ℝ ↦ dF (baryCoord u) r i) (stdSimplexSet n))
    (k : Fin n) :
    ContinuousOn (fun u : Fin n → ℝ ↦
      dF (baryCoord u) k.succ k.succ - dF (baryCoord u) 0 k.succ - (∑ i, F (baryCoord u) i) -
        baryCoord u k.succ * ∑ i, (dF (baryCoord u) k.succ i - dF (baryCoord u) 0 i))
      (stdSimplexSet n) :=
  (((hdF k.succ k.succ).sub (hdF 0 k.succ)).sub (continuousOn_sum _ fun i _ ↦ hF i)).sub
    (((continuous_apply k.succ).comp (continuous_baryCoord n)).continuousOn.mul
      (continuousOn_sum _ fun i _ ↦ (hdF k.succ i).sub (hdF 0 i)))

private lemma hasDerivAt_eulerPullback_update {n : ℕ}
    {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {dF : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {u : Fin n → ℝ} {k : Fin n}
    (hF : ∀ i, HasDerivAt (fun t ↦ F (baryCoord (Function.update u k t)) i)
      (dF (baryCoord u) k.succ i - dF (baryCoord u) 0 i) (u k)) :
    HasDerivAt (fun t ↦ eulerPullback F (Function.update u k t) k)
      (dF (baryCoord u) k.succ k.succ - dF (baryCoord u) 0 k.succ - (∑ i, F (baryCoord u) i) -
        baryCoord u k.succ * ∑ i, (dF (baryCoord u) k.succ i - dF (baryCoord u) 0 i)) (u k) := by
  rw [show (fun t ↦ eulerPullback F (Function.update u k t) k) =
      fun t ↦ F (baryCoord (Function.update u k t)) k.succ -
        t * ∑ i, F (baryCoord (Function.update u k t)) i from
    funext fun t ↦ by rw [eulerPullback_def, Function.update_self]]
  refine ((hF k.succ).sub ((hasDerivAt_id (u k)).mul
    (HasDerivAt.fun_sum fun i _ ↦ hF i))).congr_deriv ?_
  simp only [id_eq, one_mul, Function.update_eq_self, baryCoord_succ]; ring

private def baryBasisDeriv {n : ℕ} (k : Fin n) (r : Fin (n + 1)) : ℝ :=
  if r = k.succ then 1 else if r = 0 then -1 else 0

private lemma sum_baryBasisDeriv_mul {n : ℕ} (k : Fin n) (g : Fin (n + 1) → ℝ) :
    ∑ r : Fin (n + 1), baryBasisDeriv k r * g r = g k.succ - g 0 := by
  rw [Fin.sum_univ_succ]
  have h0 : baryBasisDeriv k 0 = -1 := by simp [baryBasisDeriv, (Fin.succ_ne_zero k).symm]
  have hrest : ∑ m : Fin n, baryBasisDeriv k m.succ * g m.succ = g k.succ := by
    have : ∀ m : Fin n, baryBasisDeriv k m.succ * g m.succ = if m = k then g m.succ else 0 := by
      intro m; by_cases hmk : m = k
      · subst hmk; simp [baryBasisDeriv]
      · simp [baryBasisDeriv, show m.succ ≠ k.succ from fun h ↦ hmk (Fin.succ_injective _ h), hmk]
    simp_rw [this]; simp
  rw [h0, hrest]; ring

private lemma baryCoord_update_hasDerivAt {n : ℕ} (u : Fin n → ℝ) (k : Fin n) (r : Fin (n + 1)) :
    HasDerivAt (fun t ↦ baryCoord (Function.update u k t) r) (baryBasisDeriv k r) (u k) := by
  refine Fin.cases ?_ (fun m ↦ ?_) r
  · have h0 : baryBasisDeriv k 0 = -1 := by simp [baryBasisDeriv, (Fin.succ_ne_zero k).symm]
    have hsum : ∀ t : ℝ, ∑ i : Fin n, Function.update u k t i =
        t + ∑ i ∈ Finset.univ.erase k, u i := fun t ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      exact congrArg (t + ·) (Finset.sum_congr rfl fun i hi ↦
        Function.update_of_ne (Finset.mem_erase.mp hi).1 t u)
    simp_rw [baryCoord_zero, hsum, h0]
    exact ((hasDerivAt_const (u k) (1 : ℝ)).sub
      ((hasDerivAt_id (u k)).add (hasDerivAt_const (u k) _))).congr_deriv (by ring)
  · by_cases hmk : m = k
    · subst hmk; simp only [baryCoord_succ, Function.update_self, baryBasisDeriv, ↓reduceIte]
      exact hasDerivAt_id (u m)
    · have hsne : m.succ ≠ k.succ := fun h ↦ hmk (Fin.succ_injective _ h)
      simp only [baryCoord_succ, Function.update_of_ne hmk, baryBasisDeriv, hsne,
        Fin.succ_ne_zero, ↓reduceIte]
      exact hasDerivAt_const (u k) (u m)

private lemma linForm_hasDerivAt {n : ℕ} (v : Fin (n + 1) → ℝ) (u : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t ↦ ∑ j : Fin (n + 1), v j * baryCoord (Function.update u k t) j)
      (v k.succ - v 0) (u k) := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (baryCoord_update_hasDerivAt u k j).const_mul (v j)).congr_deriv ?_
  rw [← sum_baryBasisDeriv_mul k v]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma quadForm_hasDerivAt {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) (u : Fin n → ℝ) (k : Fin n) :
    HasDerivAt (fun t ↦ ∑ r, ∑ c,
        baryCoord (Function.update u k t) r * A r c * baryCoord (Function.update u k t) c)
      (2 * (∑ c, A k.succ c * baryCoord u c - ∑ c, A 0 c * baryCoord u c)) (u k) := by
  have hd_row : ∀ r : Fin (n + 1),
      HasDerivAt (fun t ↦ ∑ c : Fin (n + 1),
          baryCoord (Function.update u k t) r * A r c * baryCoord (Function.update u k t) c)
        (∑ c : Fin (n + 1), (baryBasisDeriv k r * A r c * baryCoord u c +
          baryCoord u r * A r c * baryBasisDeriv k c)) (u k) :=
    fun r ↦ (HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦
      ((baryCoord_update_hasDerivAt u k r).mul_const (A r c)).mul
        (baryCoord_update_hasDerivAt u k c)).congr_deriv (by rw [Function.update_eq_self])
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hd_row r).congr_deriv ?_
  calc ∑ r, ∑ c, (baryBasisDeriv k r * A r c * baryCoord u c +
          baryCoord u r * A r c * baryBasisDeriv k c)
      = (∑ r, baryBasisDeriv k r * ∑ c, A r c * baryCoord u c) +
          (∑ c, baryBasisDeriv k c * ∑ r, A c r * baryCoord u r) := by
        simp_rw [Finset.sum_add_distrib]; congr 1
        · exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hA.apply c r]; ring
    _ = 2 * (∑ c, A k.succ c * baryCoord u c - ∑ c, A 0 c * baryCoord u c) := by
        rw [sum_baryBasisDeriv_mul k (fun r ↦ ∑ c, A r c * baryCoord u c)]; ring

private lemma integral_3d_euler_reduction
    {E₀ dE : Matrix (Fin 4) (Fin 4) ℝ} (hSymm : E₀.IsSymm) (hDet : E₀.det < 0)
    (hQ0 : ∀ u ∈ stdSimplexSet 3, 1 ≤ simplexQuadForm E₀ u) :
    let sd := Real.sqrt (-E₀.det); let X := (1 / 2 : ℝ) • (E₀⁻¹ * dE)
    let F₃ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun b i ↦
      sd * (∑ j, X i j * b j) / (∑ r, ∑ c, b r * E₀ r c * b c) ^ 2
    (∫ u in stdSimplexSet 3, sd * (X.trace / (simplexQuadForm E₀ u) ^ 2 -
        2 * simplexQuadForm dE u / (simplexQuadForm E₀ u) ^ 3)) =
      -∑ i : Fin 4, ∫ u in stdSimplexSet 2, F₃ (Fin.insertNth i 0 (baryCoord u)) i := by
  dsimp only; set sd := Real.sqrt (-E₀.det); set X := (1 / 2 : ℝ) • (E₀⁻¹ * dE)
  let Q : (Fin 4 → ℝ) → ℝ := fun b ↦ ∑ r, ∑ c, b r * E₀ r c * b c
  let F₃ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun b i ↦ sd * (∑ j, X i j * b j) / (Q b) ^ 2
  let dF : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := fun b r i ↦
    sd * (X i r / (Q b) ^ 2 - 4 * (∑ j, X i j * b j) * (∑ c, E₀ r c * b c) / (Q b) ^ 3)
  let dg : Fin 3 → ℝ → ℝ → ℝ → ℝ := fun k x y z ↦
    let b := baryCoord ![x, y, z]
    dF b k.succ k.succ - dF b 0 k.succ - (∑ i, F₃ b i) - b k.succ * ∑ i, (dF b k.succ i - dF b 0 i)
  have hQ_eq : ∀ u : Fin 3 → ℝ, Q (baryCoord u) = simplexQuadForm E₀ u := fun u ↦
    (simplexQuadForm_def E₀ u).symm
  have hQ_pos : ∀ u ∈ stdSimplexSet 3, 0 < Q (baryCoord u) := fun u hu ↦ by
    rw [hQ_eq u]; linarith [hQ0 u hu]
  have hEX : E₀ * X = (1 / 2 : ℝ) • dE := by
    simp only [X, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv E₀ (isUnit_iff_ne_zero.mpr hDet.ne), Matrix.one_mul]
  have hsum_dg : ∀ u ∈ stdSimplexSet 3,
      dg 0 (u 0) (u 1) (u 2) + dg 1 (u 0) (u 1) (u 2) + dg 2 (u 0) (u 1) (u 2) =
        sd * (X.trace / (simplexQuadForm E₀ u) ^ 2 -
          2 * simplexQuadForm dE u / (simplexQuadForm E₀ u) ^ 3) := by
    intro u hu; have hu_eq : ![u 0, u 1, u 2] = u := by ext k; fin_cases k <;> rfl
    set b := baryCoord u; have hQb_ne : Q b ≠ 0 := (hQ_pos u hu).ne'
    have heul : ∀ i : Fin 4, ∑ r : Fin 4, b r * dF b r i = -3 * F₃ b i := fun i ↦ by
      set L := ∑ j, X i j * b j
      have h1 : ∑ r : Fin 4, b r * (X i r / Q b ^ 2) = L / Q b ^ 2 := by
        simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
        exact congrArg (· * (Q b ^ 2)⁻¹) (Finset.sum_congr rfl fun r _ ↦ by ring)
      have h2 : ∑ r : Fin 4, b r * (4 * L * (∑ c, E₀ r c * b c) / Q b ^ 3) =
          4 * L * Q b / Q b ^ 3 := by
        calc ∑ r, b r * (4 * L * (∑ c, E₀ r c * b c) / Q b ^ 3)
            = ∑ r, (4 * L / Q b ^ 3) * ∑ c, b r * E₀ r c * b c :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [show ∑ c, b r * E₀ r c * b c = b r * ∑ c, E₀ r c * b c by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
          _ = 4 * L * Q b / Q b ^ 3 := by rw [← Finset.mul_sum]; ring
      calc ∑ r : Fin 4, b r * dF b r i
          = sd * ((∑ r, b r * (X i r / Q b ^ 2)) -
              ∑ r, b r * (4 * L * (∑ c, E₀ r c * b c) / Q b ^ 3)) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [dF, L]; ring
        _ = -3 * F₃ b i := by rw [h1, h2]; dsimp [F₃, L]; field_simp [hQb_ne]; ring
    have hmain := euler_sum_eq b (sum_baryCoord u) (F₃ b) (dF b) (by simpa using heul)
    rw [Fin.sum_univ_three] at hmain
    rw [show dg 0 (u 0) (u 1) (u 2) + dg 1 (u 0) (u 1) (u 2) + dg 2 (u 0) (u 1) (u 2) =
        ∑ i : Fin 4, dF b i i by simpa only [dg, hu_eq] using hmain]
    have hquad : ∑ i : Fin 4, (∑ j, X i j * b j) * (∑ c, E₀ i c * b c) =
        (1 / 2 : ℝ) * simplexQuadForm dE u := by
      have h1 : ∀ i : Fin 4, (∑ j, X i j * b j) * (∑ c, E₀ i c * b c) =
          ∑ c, ∑ j, b c * (E₀ c i * X i j) * b j := fun i ↦ by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hSymm.apply c i]; ring
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ c : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, b c * (E₀ c i * X i j) * b j =
          ∑ j : Fin 4, b c * ((E₀ * X) c j) * b j := fun c ↦ by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      simp_rw [h2, hEX, Matrix.smul_apply, smul_eq_mul, simplexQuadForm_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [dF, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [show ∑ i : Fin 4, 4 * (∑ j, X i j * b j) * (∑ c, E₀ i c * b c) =
        4 * ∑ i : Fin 4, (∑ j, X i j * b j) * (∑ c, E₀ i c * b c) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hquad, hQ_eq u, show ∑ i : Fin 4, X i i = X.trace from rfl]; ring
  have hQ_cont : ContinuousOn (fun u : Fin 3 → ℝ ↦ Q (baryCoord u)) (stdSimplexSet 3) := by
    rw [show (fun u ↦ Q (baryCoord u)) = simplexQuadForm E₀ from funext hQ_eq]
    exact (continuous_simplexQuadForm E₀).continuousOn
  have hF_cont : ∀ i : Fin 4,
      ContinuousOn (fun u : Fin 3 → ℝ ↦ F₃ (baryCoord u) i) (stdSimplexSet 3) := fun i ↦
    (continuousOn_const.mul (continuousOn_linForm (X i) _)).div
      (hQ_cont.pow 2) (fun u hu ↦ pow_ne_zero 2 (hQ_pos u hu).ne')
  have hdF_cont : ∀ r i : Fin 4,
      ContinuousOn (fun u : Fin 3 → ℝ ↦ dF (baryCoord u) r i) (stdSimplexSet 3) := fun r i ↦
    continuousOn_const.mul ((continuousOn_const.div (hQ_cont.pow 2)
      (fun u hu ↦ pow_ne_zero 2 (hQ_pos u hu).ne')).sub
      (((continuousOn_const.mul (continuousOn_linForm (X i) _)).mul
        (continuousOn_linForm (E₀ r) _)).div
        (hQ_cont.pow 3) (fun u hu ↦ pow_ne_zero 3 (hQ_pos u hu).ne')))
  have hdg_cont : ∀ k : Fin 3,
      ContinuousOn (fun u : Fin 3 → ℝ ↦ dg k (u 0) (u 1) (u 2)) (stdSimplexSet 3) := fun k ↦
    (continuousOn_eulerDeriv hF_cont hdF_cont k).congr fun u _ ↦ by
      simp [dg, show ![u 0, u 1, u 2] = u from by ext i; fin_cases i <;> rfl]
  have hderiv_gen : ∀ (k : Fin 3) (u : Fin 3 → ℝ), u ∈ stdSimplexSet 3 →
      HasDerivAt (fun t ↦ eulerPullback F₃ (Function.update u k t) k)
        (dg k (u 0) (u 1) (u 2)) (u k) := fun k u hu ↦ by
    have hu_eq : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
    have hupd : Function.update u k (u k) = u := Function.update_eq_self k u
    have hQb_ne : Q (baryCoord u) ≠ 0 := (hQ_pos u hu).ne'
    have hdQ2 : HasDerivAt (fun t ↦ Q (baryCoord (Function.update u k t)) ^ 2)
        (2 * Q (baryCoord u) *
          (2 * (∑ c, E₀ k.succ c * baryCoord u c - ∑ c, E₀ 0 c * baryCoord u c))) (u k) :=
      ((quadForm_hasDerivAt hSymm u k).fun_pow' 2).congr_deriv
        (by rw [hupd]; simp [Finset.sum_range_succ, Q]; ring)
    have hdF₃ : ∀ i : Fin 4, HasDerivAt (fun t ↦ F₃ (baryCoord (Function.update u k t)) i)
        (dF (baryCoord u) k.succ i - dF (baryCoord u) 0 i) (u k) := fun i ↦
      (((linForm_hasDerivAt (X i) u k).const_mul sd).fun_div hdQ2
        (by rw [hupd]; exact pow_ne_zero 2 hQb_ne)).congr_deriv (by
          rw [hupd]; simp only [dF]; field_simp [hQb_ne]; ring)
    simpa only [dg, hu_eq] using hasDerivAt_eulerPullback_update hdF₃
  rw [← setIntegral_congr_fun (measurableSet_stdSimplexSet 3) hsum_dg]
  refine integral_eulerPullback_stdSimplexSet_three_sum hF_cont (hdg_cont 0) (hdg_cont 1)
    (hdg_cont 2)
    (fun x y z h ↦ by
      simpa [show ∀ t, Function.update ![x, y, z] 0 t = ![t, y, z] from fun t ↦ by
        ext i; fin_cases i <;> rfl] using hderiv_gen 0 ![x, y, z] h)
    (fun x y z h ↦ by
      simpa [show ∀ t, Function.update ![x, y, z] 1 t = ![x, t, z] from fun t ↦ by
        ext i; fin_cases i <;> rfl] using hderiv_gen 1 ![x, y, z] h)
    (fun x y z h ↦ by
      simpa [show ∀ t, Function.update ![x, y, z] 2 t = ![x, y, t] from fun t ↦ by
        ext i; fin_cases i <;> rfl] using hderiv_gen 2 ![x, y, z] h)

private lemma schur_c_mat_identity
    {E₀ dE : Matrix (Fin 4) (Fin 4) ℝ}
    (hSymm : E₀.IsSymm) (hdESymm : dE.IsSymm) (hDet : E₀.det < 0) {i k : Fin 4} (hki : k ≠ i) :
    ∑ j : Fin 4, E₀ k j * cmatEntry E₀ dE i j =
      -(1 / 2 : ℝ) * Real.sqrt (-E₀.det) * (((1 / 2 : ℝ) • (E₀⁻¹ * dE)) i k) := by
  set C := E₀⁻¹; set dC := -(C * dE * C)
  have hC_symm : C.IsSymm := isSymm_inv_of_isSymm hSymm
  have hdC_symm : dC.IsSymm := (isSymm_mul_mul_of_isSymm hC_symm hdESymm).neg
  have hEC : E₀ * C = 1 := Matrix.mul_nonsing_inv E₀ (isUnit_iff_ne_zero.mpr hDet.ne)
  have hEC_ki : ∑ j : Fin 4, E₀ k j * C i j = 0 := by
    rw [show ∑ j : Fin 4, E₀ k j * C i j = (E₀ * C) k i by
      simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hC_symm.apply j i],
      hEC, Matrix.one_apply_ne hki]
  have hEdC_ki : ∑ j : Fin 4, E₀ k j * dC i j = -2 * ((1 / 2 : ℝ) • (C * dE)) i k := by
    have h1 : ∑ j : Fin 4, E₀ k j * dC i j = (E₀ * dC) k i := by
      simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hdC_symm.apply j i]
    have h2 : E₀ * dC = -(dE * C) := by
      simp only [dC, Matrix.mul_neg, ← Matrix.mul_assoc, hEC, Matrix.one_mul]
    have ht : (dE * C)ᵀ = C * dE := by rw [Matrix.transpose_mul, hC_symm.eq, hdESymm.eq]
    have h3 : (-(dE * C)) k i = -((C * dE) i k) := by
      rw [Matrix.neg_apply, ← ht, Matrix.transpose_apply]
    rw [h1, h2, h3]; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hfact : (1 / 4 : ℝ) * Real.sqrt (-E₀.det) *
      ((∑ j, E₀ k j * dC i j) - (dC i i / C i i) * (∑ j, E₀ k j * C i j)) =
      ∑ j : Fin 4, E₀ k j * cmatEntry E₀ dE i j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [cmatEntry, C, dC]; ring
  rw [← hfact, hEdC_ki, hEC_ki]; ring

private lemma integral_2d_euler_reduction
    {E₀ dE : Matrix (Fin 4) (Fin 4) ℝ}
    (hSymm : E₀.IsSymm) (hdESymm : dE.IsSymm) (hDet : E₀.det < 0)
    (hCof : ∀ k : Fin 4, 0 < E₀.cofactor k k) (hGe : ∀ r c : Fin 4, 1 ≤ E₀ r c) (i : Fin 4) :
    let sd := Real.sqrt (-E₀.det); let X := (1 / 2 : ℝ) • (E₀⁻¹ * dE)
    (∫ u in stdSimplexSet 2,
      sd * (∑ j, X i j * (Fin.insertNth (α := fun _ ↦ ℝ) i 0 (baryCoord u)) j) /
        (∑ p, ∑ q, (Fin.insertNth (α := fun _ ↦ ℝ) i 0 (baryCoord u)) p * E₀ p q *
          (Fin.insertNth (α := fun _ ↦ ℝ) i 0 (baryCoord u)) q) ^ 2) =
      -∑ m : Fin 3, cmatEntry E₀ dE i (i.succAbove m) *
        ∫ t in (0 : ℝ)..1,
          (∑ p : Fin 3, ∑ q : Fin 3,
            (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) p *
              E₀ (i.succAbove p) (i.succAbove q) *
              (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) q)⁻¹ := by
  dsimp only; set sd := Real.sqrt (-E₀.det); set X := (1 / 2 : ℝ) • (E₀⁻¹ * dE)
  let A : Matrix (Fin 3) (Fin 3) ℝ := E₀.submatrix i.succAbove i.succAbove
  have hA_symm : A.IsSymm := by ext a b; exact hSymm.apply (i.succAbove a) (i.succAbove b)
  let Q : (Fin 3 → ℝ) → ℝ := fun w ↦ ∑ p, ∑ q, w p * A p q * w q
  let H : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w m ↦ cmatEntry E₀ dE i (i.succAbove m) / Q w
  let dH : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ := fun w r m ↦
    -2 * cmatEntry E₀ dE i (i.succAbove m) * (∑ a, A r a * w a) / (Q w) ^ 2
  let dg : Fin 2 → ℝ → ℝ → ℝ := fun k x y ↦
    let w := baryCoord ![x, y]
    dH w k.succ k.succ - dH w 0 k.succ - (∑ m, H w m) - w k.succ * ∑ m, (dH w k.succ m - dH w 0 m)
  have hQ_eqA : ∀ u : Fin 2 → ℝ, Q (baryCoord u) = simplexQuadForm A u := fun u ↦
    (simplexQuadForm_def A u).symm
  have hQ_pos : ∀ u ∈ stdSimplexSet 2, 0 < Q (baryCoord u) := fun u hu ↦ by
    rw [hQ_eqA u]; have hAge : ∀ a b : Fin 3, 1 ≤ A a b := fun a b ↦ hGe _ _
    linarith [one_le_simplexQuadForm hAge hu]
  have hQ_ins : ∀ w : Fin 3 → ℝ,
      (∑ p : Fin 4, ∑ q : Fin 4,
        (Fin.insertNth (α := fun _ ↦ ℝ) i 0 w) p * E₀ p q *
          (Fin.insertNth (α := fun _ ↦ ℝ) i 0 w) q) = Q w := fun w ↦ by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]; rfl
  have hcmat_self : cmatEntry E₀ dE i i = 0 := by
    have hCii_ne : E₀⁻¹ i i ≠ 0 := by
      rw [show E₀⁻¹ i i = E₀.det⁻¹ * E₀.cofactor i i by
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
          Matrix.cofactor_apply]]
      exact mul_ne_zero (inv_ne_zero hDet.ne) (hCof i).ne'
    simp only [cmatEntry, div_self hCii_ne, one_mul, sub_self, mul_zero]
  have hsum_dg : ∀ u ∈ stdSimplexSet 2, dg 0 (u 0) (u 1) + dg 1 (u 0) (u 1) =
      sd * (∑ j, X i j * (Fin.insertNth (α := fun _ ↦ ℝ) i 0 (baryCoord u)) j) /
        (∑ p, ∑ q, (Fin.insertNth (α := fun _ ↦ ℝ) i 0 (baryCoord u)) p * E₀ p q *
          (Fin.insertNth (α := fun _ ↦ ℝ) i 0 (baryCoord u)) q) ^ 2 := by
    intro u hu; have hu_eq : ![u 0, u 1] = u := by ext k; fin_cases k <;> rfl
    set w := baryCoord u; have hQw_ne : Q w ≠ 0 := (hQ_pos u hu).ne'
    have heul : ∀ m : Fin 3, ∑ r : Fin 3, w r * dH w r m = -2 * H w m := fun m ↦ by
      calc ∑ r, w r * dH w r m
          = (-2 * cmatEntry E₀ dE i (i.succAbove m) / Q w ^ 2) * ∑ r, ∑ a, w r * A r a * w a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp only [dH]
            rw [show ∑ a, w r * A r a * w a = w r * ∑ a, A r a * w a by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
        _ = -2 * H w m := by dsimp [H, Q]; field_simp [hQw_ne]
    have hmain := euler_sum_eq w (sum_baryCoord u) (H w) (dH w) (by simpa using heul)
    rw [Fin.sum_univ_two] at hmain
    rw [show dg 0 (u 0) (u 1) + dg 1 (u 0) (u 1) = ∑ m : Fin 3, dH w m m by
      simpa only [dg, hu_eq] using hmain, hQ_ins w,
      show ∑ j : Fin 4, X i j * (Fin.insertNth (α := fun _ ↦ ℝ) i 0 w) j =
        ∑ a : Fin 3, X i (i.succAbove a) * w a by rw [Fin.sum_univ_succAbove _ i]; simp]
    simp only [dH, ← Finset.sum_div]; congr 1
    calc ∑ m : Fin 3, -2 * cmatEntry E₀ dE i (i.succAbove m) * ∑ a : Fin 3, A m a * w a
        = ∑ a : Fin 3, (-2 * ∑ m : Fin 3, E₀ (i.succAbove a) (i.succAbove m) *
            cmatEntry E₀ dE i (i.succAbove m)) * w a := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [show A m a = E₀ (i.succAbove a) (i.succAbove m) from hSymm.apply _ _]; ring
      _ = ∑ a : Fin 3, (sd * X i (i.succAbove a)) * w a := Finset.sum_congr rfl fun a _ ↦ by
          have hfull : ∑ m : Fin 3, E₀ (i.succAbove a) (i.succAbove m) *
              cmatEntry E₀ dE i (i.succAbove m) =
              ∑ j : Fin 4, E₀ (i.succAbove a) j * cmatEntry E₀ dE i j := by
            rw [Fin.sum_univ_succAbove _ i, hcmat_self, mul_zero, zero_add]
          rw [hfull, schur_c_mat_identity hSymm hdESymm hDet (Fin.succAbove_ne i a)]; ring
      _ = sd * ∑ a : Fin 3, X i (i.succAbove a) * w a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ_cont : ContinuousOn (fun u : Fin 2 → ℝ ↦ Q (baryCoord u)) (stdSimplexSet 2) := by
    rw [show (fun u ↦ Q (baryCoord u)) = simplexQuadForm A from funext hQ_eqA]
    exact (continuous_simplexQuadForm A).continuousOn
  have hH_cont : ∀ m : Fin 3,
      ContinuousOn (fun u : Fin 2 → ℝ ↦ H (baryCoord u) m) (stdSimplexSet 2) := fun m ↦
    continuousOn_const.div hQ_cont (fun u hu ↦ (hQ_pos u hu).ne')
  have hdH_cont : ∀ r m : Fin 3,
      ContinuousOn (fun u : Fin 2 → ℝ ↦ dH (baryCoord u) r m) (stdSimplexSet 2) := fun r m ↦
    (continuousOn_const.mul (continuousOn_linForm (A r) _)).div
      (hQ_cont.pow 2) (fun u hu ↦ pow_ne_zero 2 (hQ_pos u hu).ne')
  have hdg_cont : ∀ k : Fin 2,
      ContinuousOn (fun u : Fin 2 → ℝ ↦ dg k (u 0) (u 1)) (stdSimplexSet 2) := fun k ↦
    (continuousOn_eulerDeriv hH_cont hdH_cont k).congr fun u _ ↦ by
      simp [dg, show ![u 0, u 1] = u from by ext r; fin_cases r <;> rfl]
  have hderiv_gen : ∀ (k : Fin 2) (u : Fin 2 → ℝ), u ∈ stdSimplexSet 2 →
      HasDerivAt (fun t ↦ eulerPullback H (Function.update u k t) k)
        (dg k (u 0) (u 1)) (u k) := fun k u hu ↦ by
    have hu_eq : ![u 0, u 1] = u := by ext r; fin_cases r <;> rfl
    have hupd : Function.update u k (u k) = u := Function.update_eq_self k u
    have hQw_ne : Q (baryCoord u) ≠ 0 := (hQ_pos u hu).ne'
    have hdH_m : ∀ m : Fin 3, HasDerivAt (fun t ↦ H (baryCoord (Function.update u k t)) m)
        (dH (baryCoord u) k.succ m - dH (baryCoord u) 0 m) (u k) := fun m ↦
      ((hasDerivAt_const (u k) (cmatEntry E₀ dE i (i.succAbove m))).fun_div
        (quadForm_hasDerivAt hA_symm u k) (by rw [hupd]; exact hQw_ne)).congr_deriv (by
          rw [hupd]; simp only [dH]
          rw [show (∑ p, ∑ q, baryCoord u p * A p q * baryCoord u q) = Q (baryCoord u) from rfl]
          field_simp [hQw_ne]; ring)
    simpa only [dg, hu_eq] using hasDerivAt_eulerPullback_update hdH_m
  rw [← setIntegral_congr_fun (measurableSet_stdSimplexSet 2) hsum_dg,
    integral_eulerPullback_stdSimplexSet_two_sum hH_cont (hdg_cont 0) (hdg_cont 1)
      (fun x y h ↦ by
        simpa [show ∀ t, Function.update ![x, y] 0 t = ![t, y] from fun t ↦ by
          ext r; fin_cases r <;> rfl] using hderiv_gen 0 ![x, y] h)
      (fun x y h ↦ by
        simpa [show ∀ t, Function.update ![x, y] 1 t = ![x, t] from fun t ↦ by
          ext r; fin_cases r <;> rfl] using hderiv_gen 1 ![x, y] h)]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by
    change ∫ t in (0 : ℝ)..1, cmatEntry E₀ dE i (i.succAbove m) /
        Q (Fin.insertNth m 0 ![1 - t, t]) =
      cmatEntry E₀ dE i (i.succAbove m) * ∫ t in (0 : ℝ)..1, (Q (Fin.insertNth m 0 ![1 - t, t]))⁻¹
    simp_rw [div_eq_mul_inv]; exact intervalIntegral.integral_const_mul ..

private lemma edge_quad_insertNth_eq
    {E₀ : Matrix (Fin 4) (Fin 4) ℝ} (hSymm : E₀.IsSymm) (hDiag : ∀ k : Fin 4, E₀ k k = 1)
    {i : Fin 4} {m : Fin 3} {a b : Fin 4}
    (ha : i.succAbove (m.succAbove 0) = a) (hb : i.succAbove (m.succAbove 1) = b) (t : ℝ) :
    (∑ p : Fin 3, ∑ q : Fin 3,
      (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) p * E₀ (i.succAbove p) (i.succAbove q) *
        (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) q) =
      t ^ 2 + 2 * t * (1 - t) * E₀ a b + (1 - t) ^ 2 := by
  rw [Fin.sum_univ_succAbove _ m]
  simp only [Fin.insertNth_apply_same, zero_mul, Finset.sum_const_zero, zero_add]
  have hinner : ∀ p : Fin 2,
      (∑ q : Fin 3, (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) (m.succAbove p) *
        E₀ (i.succAbove (m.succAbove p)) (i.succAbove q) *
        (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) q) =
      ∑ q : Fin 2, (![1 - t, t] : Fin 2 → ℝ) p *
        E₀ (i.succAbove (m.succAbove p)) (i.succAbove (m.succAbove q)) *
        (![1 - t, t] : Fin 2 → ℝ) q := fun p ↦ by rw [Fin.sum_univ_succAbove _ m]; simp
  simp_rw [hinner, Fin.sum_univ_two, ha, hb, hDiag a, hDiag b, hSymm.apply b a]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma double_sum_euler_eq
    {E₀ : Matrix (Fin 4) (Fin 4) ℝ} (hSymm : E₀.IsSymm) (hDiag : ∀ k : Fin 4, E₀ k k = 1)
    (hOff : ∀ r c : Fin 4, r ≠ c → 1 < E₀ r c) (cmat : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ m : Fin 3, cmat i (i.succAbove m) *
      ∫ t in (0 : ℝ)..1,
        (∑ p : Fin 3, ∑ q : Fin 3,
          (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) p *
            E₀ (i.succAbove p) (i.succAbove q) *
            (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) q)⁻¹) =
      (cmat 0 1 + cmat 1 0) * (Real.arcosh (E₀ 2 3) / Real.sqrt (E₀ 2 3 ^ 2 - 1)) +
      (cmat 0 2 + cmat 2 0) * (Real.arcosh (E₀ 1 3) / Real.sqrt (E₀ 1 3 ^ 2 - 1)) +
      (cmat 0 3 + cmat 3 0) * (Real.arcosh (E₀ 1 2) / Real.sqrt (E₀ 1 2 ^ 2 - 1)) +
      (cmat 1 2 + cmat 2 1) * (Real.arcosh (E₀ 0 3) / Real.sqrt (E₀ 0 3 ^ 2 - 1)) +
      (cmat 1 3 + cmat 3 1) * (Real.arcosh (E₀ 0 2) / Real.sqrt (E₀ 0 2 ^ 2 - 1)) +
      (cmat 2 3 + cmat 3 2) * (Real.arcosh (E₀ 0 1) / Real.sqrt (E₀ 0 1 ^ 2 - 1)) := by
  let I : Fin 4 → Fin 3 → ℝ := fun i m ↦ ∫ t in (0 : ℝ)..1,
    (∑ p : Fin 3, ∑ q : Fin 3,
      (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) p *
        E₀ (i.succAbove p) (i.succAbove q) *
        (Fin.insertNth (α := fun _ ↦ ℝ) m 0 ![1 - t, t]) q)⁻¹
  have heval : ∀ (i : Fin 4) (m : Fin 3) (a b : Fin 4),
      i.succAbove (m.succAbove 0) = a → i.succAbove (m.succAbove 1) = b → a ≠ b →
      I i m = Real.arcosh (E₀ a b) / Real.sqrt (E₀ a b ^ 2 - 1) := fun i m a b ha hb hab ↦ by
    dsimp only [I]; simp_rw [edge_quad_insertNth_eq hSymm hDiag ha hb]
    exact integral_inv_edgeQuad (hOff a b hab)
  change (∑ i : Fin 4, ∑ m : Fin 3, cmat i (i.succAbove m) * I i m) = _
  rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_three]
  rw [heval 0 0 2 3 rfl rfl (by decide), heval 0 1 1 3 rfl rfl (by decide),
    heval 0 2 1 2 rfl rfl (by decide), heval 1 0 2 3 rfl rfl (by decide),
    heval 1 1 0 3 rfl rfl (by decide), heval 1 2 0 2 rfl rfl (by decide),
    heval 2 0 1 3 rfl rfl (by decide), heval 2 1 0 3 rfl rfl (by decide),
    heval 2 2 0 1 rfl rfl (by decide), heval 3 0 1 2 rfl rfl (by decide),
    heval 3 1 0 2 rfl rfl (by decide), heval 3 2 0 1 rfl rfl (by decide)]
  change cmat 0 1 * _ + cmat 0 2 * _ + cmat 0 3 * _ +
    (cmat 1 0 * _ + cmat 1 2 * _ + cmat 1 3 * _) +
    (cmat 2 0 * _ + cmat 2 1 * _ + cmat 2 3 * _) +
    (cmat 3 0 * _ + cmat 3 1 * _ + cmat 3 2 * _) = _
  ring

/-! ### 5. Main 3D hyperbolic Schläfli differential volume theorems -/

section SchlafliMain
variable {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {dE : Matrix (Fin 4) (Fin 4) ℝ} {s₀ : ℝ}
  (hSymm : (E s₀).IsSymm) (hdESymm : dE.IsSymm) (hDiag : ∀ i : Fin 4, E s₀ i i = 1)
  (hDeriv : ∀ i j : Fin 4, HasDerivAt (fun s ↦ E s i j) (dE i j) s₀)
  (hDet : (E s₀).det < 0) (hCof : ∀ i : Fin 4, 0 < (E s₀).cofactor i i)
include hSymm hdESymm hDiag hDeriv hDet hCof

private lemma cmat_pair_eq_neg_half_dtheta
    {i j a b : Fin 4} (hij : i ≠ j) (hab : a ≠ b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    (hEdge : 1 < E s₀ a b) {dθ : ℝ}
    (hθ : HasDerivAt (fun s ↦ matrixFaceAngle (E s) i j) dθ s₀) :
    (cmatEntry (E s₀) dE i j + cmatEntry (E s₀) dE j i) *
        (Real.arcosh (E s₀ a b) / Real.sqrt (E s₀ a b ^ 2 - 1)) =
      -(1 / 2 : ℝ) * Real.arcosh (E s₀ a b) * dθ := by
  have huniq := hθ.unique (hasDerivAt_matrixFaceAngle hSymm hdESymm hDiag hDeriv hDet hCof
    hij hab hai haj hbi hbj hEdge)
  have hC_symm : (E s₀)⁻¹.IsSymm := isSymm_inv_of_isSymm hSymm
  have hdC_symm : (-((E s₀)⁻¹ * dE * (E s₀)⁻¹)).IsSymm :=
    (isSymm_mul_mul_of_isSymm hC_symm hdESymm).neg
  dsimp only [cmatEntry]; rw [huniq, hC_symm.apply i j, hdC_symm.apply i j]
  field_simp [(Real.sqrt_pos.mpr (by nlinarith : 0 < E s₀ a b ^ 2 - 1)).ne']; ring

variable (hOff : ∀ i j : Fin 4, i ≠ j → 1 < E s₀ i j)
include hOff

/-- **The 3D Hyperbolic Schläfli Differential Volume Formula** (`HasDerivAt` form with explicit
dihedral angle derivatives `dθ`). -/
theorem hasDerivAt_projSimplexVolume {dθ : Fin 4 → Fin 4 → ℝ}
    (hθ : ∀ i j : Fin 4, i < j →
      HasDerivAt (fun s ↦ matrixFaceAngle (E s) i j) (dθ i j) s₀) :
    HasDerivAt (fun s ↦ projSimplexVolume (E s))
      (-(1 / 2 : ℝ) * (
        Real.arcosh (E s₀ 2 3) * dθ 0 1 + Real.arcosh (E s₀ 1 3) * dθ 0 2 +
        Real.arcosh (E s₀ 1 2) * dθ 0 3 + Real.arcosh (E s₀ 0 3) * dθ 1 2 +
        Real.arcosh (E s₀ 0 2) * dθ 1 3 + Real.arcosh (E s₀ 0 1) * dθ 2 3)) s₀ := by
  have hGe : ∀ r c : Fin 4, 1 ≤ E s₀ r c := fun r c ↦ by
    by_cases hrc : r = c
    · subst hrc; rw [hDiag r]
    · exact (hOff r c hrc).le
  have hQ0 : ∀ u ∈ stdSimplexSet 3, 1 ≤ simplexQuadForm (E s₀) u := fun _ hu ↦
    one_le_simplexQuadForm hGe hu
  refine (hasDerivAt_projSimplexVolume_integral hDeriv hDet hQ0).congr_deriv ?_
  rw [integral_3d_euler_reduction hSymm hDet hQ0]
  have h2d := fun i : Fin 4 ↦ integral_2d_euler_reduction hSymm hdESymm hDet hCof hGe i
  simp_rw [h2d, Finset.sum_neg_distrib, neg_neg]
  rw [double_sum_euler_eq hSymm hDiag hOff (cmatEntry (E s₀) dE)]
  have hp := fun {i j a b : Fin 4} hij hab hai haj hbi hbj (h : i < j) ↦
    cmat_pair_eq_neg_half_dtheta hSymm hdESymm hDiag hDeriv hDet hCof
      hij hab hai haj hbi hbj (hOff a b hab) (hθ i j h)
  rw [hp (i := 0) (j := 1) (a := 2) (b := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      hp (i := 0) (j := 2) (a := 1) (b := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      hp (i := 0) (j := 3) (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      hp (i := 1) (j := 2) (a := 0) (b := 3) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      hp (i := 1) (j := 3) (a := 0) (b := 2) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
      hp (i := 2) (j := 3) (a := 0) (b := 1) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
  ring

/-- **The 3D Hyperbolic Schläfli Differential Volume Formula** (`HasDerivAt` form using `deriv` of
each `matrixFaceAngle`, requiring no separate `dθ` argument). -/
theorem hasDerivAt_projSimplexVolume_deriv :
    HasDerivAt (fun s ↦ projSimplexVolume (E s))
      (-(1 / 2 : ℝ) * (
        Real.arcosh (E s₀ 2 3) * deriv (fun s ↦ matrixFaceAngle (E s) 0 1) s₀ +
        Real.arcosh (E s₀ 1 3) * deriv (fun s ↦ matrixFaceAngle (E s) 0 2) s₀ +
        Real.arcosh (E s₀ 1 2) * deriv (fun s ↦ matrixFaceAngle (E s) 0 3) s₀ +
        Real.arcosh (E s₀ 0 3) * deriv (fun s ↦ matrixFaceAngle (E s) 1 2) s₀ +
        Real.arcosh (E s₀ 0 2) * deriv (fun s ↦ matrixFaceAngle (E s) 1 3) s₀ +
        Real.arcosh (E s₀ 0 1) * deriv (fun s ↦ matrixFaceAngle (E s) 2 3) s₀)) s₀ := by
  refine hasDerivAt_projSimplexVolume hSymm hdESymm hDiag hDeriv hDet hCof hOff
    (dθ := fun i j ↦ deriv (fun s ↦ matrixFaceAngle (E s) i j) s₀) fun i j hij ↦ ?_
  obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := exists_compl_pair hij.ne
  exact (hasDerivAt_matrixFaceAngle hSymm hdESymm hDiag hDeriv hDet hCof
    hij.ne hab hai haj hbi hbj (hOff a b hab)).differentiableAt.hasDerivAt

/-- Equality form (`deriv`) of the 3D hyperbolic Schläfli differential volume formula. -/
theorem deriv_projSimplexVolume :
    deriv (fun s ↦ projSimplexVolume (E s)) s₀ =
      -(1 / 2 : ℝ) * (
        Real.arcosh (E s₀ 2 3) * deriv (fun s ↦ matrixFaceAngle (E s) 0 1) s₀ +
        Real.arcosh (E s₀ 1 3) * deriv (fun s ↦ matrixFaceAngle (E s) 0 2) s₀ +
        Real.arcosh (E s₀ 1 2) * deriv (fun s ↦ matrixFaceAngle (E s) 0 3) s₀ +
        Real.arcosh (E s₀ 0 3) * deriv (fun s ↦ matrixFaceAngle (E s) 1 2) s₀ +
        Real.arcosh (E s₀ 0 2) * deriv (fun s ↦ matrixFaceAngle (E s) 1 3) s₀ +
        Real.arcosh (E s₀ 0 1) * deriv (fun s ↦ matrixFaceAngle (E s) 2 3) s₀) :=
  (hasDerivAt_projSimplexVolume_deriv hSymm hdESymm hDiag hDeriv hDet hCof hOff).deriv

/-- Single-angle Schläfli corollary varying only the dihedral angle `(0, 1)` opposite `(2, 3)`. -/
theorem hasDerivAt_projSimplexVolume_single_angle {r : ℝ}
    (h01 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 0 1) r s₀)
    (h02 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 0 2) 0 s₀)
    (h03 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 0 3) 0 s₀)
    (h12 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 1 2) 0 s₀)
    (h13 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 1 3) 0 s₀)
    (h23 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 2 3) 0 s₀) :
    HasDerivAt (fun s ↦ projSimplexVolume (E s))
      (-(1 / 2 : ℝ) * Real.arcosh (E s₀ 2 3) * r) s₀ := by
  let dθ : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then r else 0
  have hθ : ∀ i j : Fin 4, i < j →
      HasDerivAt (fun s ↦ matrixFaceAngle (E s) i j) (dθ i j) s₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [dθ]
  simpa [dθ, mul_assoc] using
    hasDerivAt_projSimplexVolume hSymm hdESymm hDiag hDeriv hDet hCof hOff hθ

/-- Single-angle Schläfli corollary varying only the dihedral angle `(2, 3)` opposite `(0, 1)`. -/
theorem hasDerivAt_projSimplexVolume_single_angle_two_three {r : ℝ}
    (h01 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 0 1) 0 s₀)
    (h02 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 0 2) 0 s₀)
    (h03 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 0 3) 0 s₀)
    (h12 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 1 2) 0 s₀)
    (h13 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 1 3) 0 s₀)
    (h23 : HasDerivAt (fun s ↦ matrixFaceAngle (E s) 2 3) r s₀) :
    HasDerivAt (fun s ↦ projSimplexVolume (E s))
      (-(1 / 2 : ℝ) * Real.arcosh (E s₀ 0 1) * r) s₀ := by
  let dθ : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = 2 ∧ j = 3 then r else 0
  have hθ : ∀ i j : Fin 4, i < j →
      HasDerivAt (fun s ↦ matrixFaceAngle (E s) i j) (dθ i j) s₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [dθ]
  simpa [dθ, mul_assoc] using
    hasDerivAt_projSimplexVolume hSymm hdESymm hDiag hDeriv hDet hCof hOff hθ

end SchlafliMain

/-- Convenience form of `hasDerivAt_projSimplexVolume` when `E s` is symmetric near `s₀`,
inferring `dE.IsSymm` automatically. -/
theorem hasDerivAt_projSimplexVolume_of_isSymm
    {E : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {dE : Matrix (Fin 4) (Fin 4) ℝ}
    {dθ : Fin 4 → Fin 4 → ℝ} {s₀ : ℝ}
    (hSymm : ∀ᶠ s in 𝓝 s₀, (E s).IsSymm) (hDiag : ∀ i : Fin 4, E s₀ i i = 1)
    (hDeriv : ∀ i j : Fin 4, HasDerivAt (fun s ↦ E s i j) (dE i j) s₀)
    (hDet : (E s₀).det < 0) (hCof : ∀ i : Fin 4, 0 < (E s₀).cofactor i i)
    (hOff : ∀ i j : Fin 4, i ≠ j → 1 < E s₀ i j)
    (hθ : ∀ i j : Fin 4, i < j →
      HasDerivAt (fun s ↦ matrixFaceAngle (E s) i j) (dθ i j) s₀) :
    HasDerivAt (fun s ↦ projSimplexVolume (E s))
      (-(1 / 2 : ℝ) * (
        Real.arcosh (E s₀ 2 3) * dθ 0 1 + Real.arcosh (E s₀ 1 3) * dθ 0 2 +
        Real.arcosh (E s₀ 1 2) * dθ 0 3 + Real.arcosh (E s₀ 0 3) * dθ 1 2 +
        Real.arcosh (E s₀ 0 2) * dθ 1 3 + Real.arcosh (E s₀ 0 1) * dθ 2 3)) s₀ := by
  have hdESymm : dE.IsSymm := by
    ext i j
    have hev : (fun s ↦ E s i j) =ᶠ[𝓝 s₀] fun s ↦ E s j i := by
      filter_upwards [hSymm] with s hs; exact (hs.apply i j).symm
    exact ((hDeriv j i).congr_of_eventuallyEq hev).unique (hDeriv i j)
  exact hasDerivAt_projSimplexVolume hSymm.self_of_nhds hdESymm hDiag hDeriv hDet hCof hOff hθ

/-- Specialization of `hasDerivAt_projSimplexVolume` to `Matrix.unitDiagSymm4` families. -/
theorem hasDerivAt_projSimplexVolume_unitDiagSymm4
    {x01 x02 x03 x12 x13 x23 : ℝ → ℝ} {dx01 dx02 dx03 dx12 dx13 dx23 : ℝ}
    {dθ : Fin 4 → Fin 4 → ℝ} {s₀ : ℝ}
    (h01 : HasDerivAt x01 dx01 s₀) (h02 : HasDerivAt x02 dx02 s₀) (h03 : HasDerivAt x03 dx03 s₀)
    (h12 : HasDerivAt x12 dx12 s₀) (h13 : HasDerivAt x13 dx13 s₀) (h23 : HasDerivAt x23 dx23 s₀)
    (hDet : (Matrix.unitDiagSymm4 (x01 s₀) (x02 s₀) (x03 s₀)
      (x12 s₀) (x13 s₀) (x23 s₀)).det < 0)
    (hCof : ∀ i : Fin 4, 0 < (Matrix.unitDiagSymm4 (x01 s₀) (x02 s₀) (x03 s₀)
      (x12 s₀) (x13 s₀) (x23 s₀)).cofactor i i)
    (hgt : 1 < x01 s₀ ∧ 1 < x02 s₀ ∧ 1 < x03 s₀ ∧ 1 < x12 s₀ ∧ 1 < x13 s₀ ∧ 1 < x23 s₀)
    (hθ : ∀ i j : Fin 4, i < j →
      HasDerivAt (fun s ↦ matrixFaceAngle
        (Matrix.unitDiagSymm4 (x01 s) (x02 s) (x03 s) (x12 s) (x13 s) (x23 s)) i j)
        (dθ i j) s₀) :
    HasDerivAt (fun s ↦ projSimplexVolume
      (Matrix.unitDiagSymm4 (x01 s) (x02 s) (x03 s) (x12 s) (x13 s) (x23 s)))
      (-(1 / 2 : ℝ) * (
        Real.arcosh (x23 s₀) * dθ 0 1 + Real.arcosh (x13 s₀) * dθ 0 2 +
        Real.arcosh (x12 s₀) * dθ 0 3 + Real.arcosh (x03 s₀) * dθ 1 2 +
        Real.arcosh (x02 s₀) * dθ 1 3 + Real.arcosh (x01 s₀) * dθ 2 3)) s₀ := by
  let E : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦
    Matrix.unitDiagSymm4 (x01 s) (x02 s) (x03 s) (x12 s) (x13 s) (x23 s)
  let dE : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![0, dx01, dx02, dx03], ![dx01, 0, dx12, dx13],
      ![dx02, dx12, 0, dx23], ![dx03, dx13, dx23, 0]]
  refine hasDerivAt_projSimplexVolume (E := E) (dE := dE) (Matrix.isSymm_unitDiagSymm4 ..)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact hasDerivAt_const s₀ (1 : ℝ) | exact h01 | exact h02 | exact h03
              | exact h12 | exact h13 | exact h23)
    hDet hCof (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hgt.1 | exact hgt.2.1 | exact hgt.2.2.1
              | exact hgt.2.2.2.1 | exact hgt.2.2.2.2.1 | exact hgt.2.2.2.2.2) hθ

/-! ### 6. Regular hyperbolic tetrahedron witnesses -/

/-- Exact volume derivative of a regular hyperbolic tetrahedron parameterized by `c = cosh ℓ`,
where `1 < c`. -/
theorem hasDerivAt_projSimplexVolume_regular {c₀ : ℝ} (hc₀ : 1 < c₀) :
    HasDerivAt (fun c : ℝ ↦ projSimplexVolume (Matrix.unitDiagSymm4 c c c c c c))
      (3 * Real.arcosh c₀ / ((2 * c₀ + 1) * Real.sqrt ((3 * c₀ + 1) * (c₀ + 1)))) c₀ := by
  have hDet : (Matrix.unitDiagSymm4 c₀ c₀ c₀ c₀ c₀ c₀).det < 0 := by
    have hfac : (Matrix.unitDiagSymm4 c₀ c₀ c₀ c₀ c₀ c₀).det = -(c₀ - 1) ^ 3 * (3 * c₀ + 1) := by
      rw [Matrix.det_unitDiagSymm4]; ring
    rw [hfac]; nlinarith [pow_pos (sub_pos.mpr hc₀) 3]
  have hCof_diag : ∀ (c : ℝ) (i : Fin 4),
      (Matrix.unitDiagSymm4 c c c c c c).cofactor i i = (c - 1) ^ 2 * (2 * c + 1) := fun c i ↦ by
    match i with
    | 0 => rw [Matrix.cofactor_unitDiagSymm4_zero_zero]; ring
    | 1 => rw [Matrix.cofactor_unitDiagSymm4_one_one]; ring
    | 2 => rw [Matrix.cofactor_unitDiagSymm4_two_two]; ring
    | 3 => rw [Matrix.cofactor_unitDiagSymm4_three_three]; ring
  have hCof_off : ∀ (c : ℝ) (i j : Fin 4), i < j →
      (Matrix.unitDiagSymm4 c c c c c c).cofactor i j = -c * (c - 1) ^ 2 := fun c i j hij ↦ by
    have hlt : i.1 < j.1 := hij
    have hnat : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 0 ∧ j.1 = 3) ∨
        (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) ∨ (i.1 = 2 ∧ j.1 = 3) := by omega
    rcases hnat with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · rw [show i = 0 from Fin.ext p, show j = 1 from Fin.ext q,
        Matrix.cofactor_unitDiagSymm4_zero_one]; ring
    · rw [show i = 0 from Fin.ext p, show j = 2 from Fin.ext q,
        Matrix.cofactor_unitDiagSymm4_zero_two]; ring
    · rw [show i = 0 from Fin.ext p, show j = 3 from Fin.ext q,
        Matrix.cofactor_unitDiagSymm4_zero_three]; ring
    · rw [show i = 1 from Fin.ext p, show j = 2 from Fin.ext q,
        Matrix.cofactor_unitDiagSymm4_one_two]; ring
    · rw [show i = 1 from Fin.ext p, show j = 3 from Fin.ext q,
        Matrix.cofactor_unitDiagSymm4_one_three]; ring
    · rw [show i = 2 from Fin.ext p, show j = 3 from Fin.ext q,
        Matrix.cofactor_unitDiagSymm4_two_three]; ring
  have hCof : ∀ i : Fin 4, 0 < (Matrix.unitDiagSymm4 c₀ c₀ c₀ c₀ c₀ c₀).cofactor i i := fun i ↦ by
    rw [hCof_diag]; positivity
  have hAngle : ∀ i j : Fin 4, i < j →
      HasDerivAt (fun c : ℝ ↦ matrixFaceAngle (Matrix.unitDiagSymm4 c c c c c c) i j)
        (-(1 / ((2 * c₀ + 1) * Real.sqrt ((3 * c₀ + 1) * (c₀ + 1))))) c₀ := fun i j hij ↦ by
    have hEv : (fun c : ℝ ↦ matrixFaceAngle (Matrix.unitDiagSymm4 c c c c c c) i j) =ᶠ[𝓝 c₀]
        fun c ↦ Real.arccos (c / (2 * c + 1)) := by
      filter_upwards [Ioi_mem_nhds hc₀] with c (hc : 1 < c)
      rw [matrixFaceAngle_def, hCof_diag c i, hCof_diag c j, hCof_off c i j hij,
        Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (c - 1) ^ 2 * (2 * c + 1))]
      congr 1; field_simp [show (c - 1) ^ 2 ≠ 0 by positivity, show 2 * c + 1 ≠ 0 by linarith]
    have hden : HasDerivAt (fun c : ℝ ↦ 2 * c + 1) 2 c₀ := by
      simpa using ((hasDerivAt_id c₀).const_mul 2).add_const (1 : ℝ)
    have hfrac : HasDerivAt (fun c : ℝ ↦ c / (2 * c + 1)) (1 / (2 * c₀ + 1) ^ 2) c₀ := by
      refine ((hasDerivAt_id c₀).fun_div hden (by linarith)).congr_deriv ?_
      simp only [id_eq]; field_simp [show 2 * c₀ + 1 ≠ 0 by linarith]; ring
    have hne : c₀ / (2 * c₀ + 1) ≠ -1 ∧ c₀ / (2 * c₀ + 1) ≠ 1 :=
      ⟨fun h ↦ by linarith [(div_eq_iff (show 2 * c₀ + 1 ≠ 0 by linarith)).mp h],
       fun h ↦ by linarith [(div_eq_iff (show 2 * c₀ + 1 ≠ 0 by linarith)).mp h]⟩
    have hcomp := by
      simpa only [Function.comp_def] using! (Real.hasDerivAt_arccos hne.1 hne.2).comp c₀ hfrac
    refine (hcomp.congr_of_eventuallyEq hEv).congr_deriv ?_
    have h1 : 1 - (c₀ / (2 * c₀ + 1)) ^ 2 = ((3 * c₀ + 1) * (c₀ + 1)) / (2 * c₀ + 1) ^ 2 := by
      field_simp [show 2 * c₀ + 1 ≠ 0 by linarith]; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith : 0 ≤ 2 * c₀ + 1)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < (3 * c₀ + 1) * (c₀ + 1))).ne',
      show 2 * c₀ + 1 ≠ 0 by linarith]
  exact (hasDerivAt_projSimplexVolume_unitDiagSymm4 (x01 := fun c ↦ c) (x02 := fun c ↦ c)
    (x03 := fun c ↦ c) (x12 := fun c ↦ c) (x13 := fun c ↦ c) (x23 := fun c ↦ c)
    (hasDerivAt_id c₀) (hasDerivAt_id c₀) (hasDerivAt_id c₀) (hasDerivAt_id c₀)
    (hasDerivAt_id c₀) (hasDerivAt_id c₀) hDet hCof ⟨hc₀, hc₀, hc₀, hc₀, hc₀, hc₀⟩
    hAngle).congr_deriv (by ring)

/-- Regular hyperbolic tetrahedron volume derivative parameterized by edge length `ℓ > 0`
(`c = cosh ℓ`). -/
theorem hasDerivAt_projSimplexVolume_regular_cosh {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) :
    HasDerivAt
      (fun ℓ : ℝ ↦ projSimplexVolume (Matrix.unitDiagSymm4 (Real.cosh ℓ) (Real.cosh ℓ)
        (Real.cosh ℓ) (Real.cosh ℓ) (Real.cosh ℓ) (Real.cosh ℓ)))
      (3 * ℓ₀ * Real.sinh ℓ₀ /
        ((2 * Real.cosh ℓ₀ + 1) * Real.sqrt ((3 * Real.cosh ℓ₀ + 1) * (Real.cosh ℓ₀ + 1)))) ℓ₀ := by
  have hc : 1 < Real.cosh ℓ₀ := Real.one_lt_cosh.mpr hℓ₀.ne'
  refine ((hasDerivAt_projSimplexVolume_regular hc).comp ℓ₀
    (Real.hasDerivAt_cosh ℓ₀)).congr_deriv ?_
  rw [Real.arcosh_cosh hℓ₀.le]; ring

/-- Concrete non-vacuity witness at `c₀ = 2` (`ℓ₀ = arcosh 2`):
`d/dc|_{c = 2} projSimplexVolume (unitDiagSymm4 c c c c c c) = 3 * arcosh 2 / (5 * √21)`. -/
theorem hasDerivAt_projSimplexVolume_regular_two :
    HasDerivAt (fun c : ℝ ↦ projSimplexVolume (Matrix.unitDiagSymm4 c c c c c c))
      (3 * Real.arcosh 2 / (5 * Real.sqrt 21)) 2 :=
  (hasDerivAt_projSimplexVolume_regular (by norm_num : (1 : ℝ) < 2)).congr_deriv (by norm_num)

end TauCeti.Hyperboloid
