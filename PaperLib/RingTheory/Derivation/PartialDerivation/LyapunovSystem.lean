module

public import PaperLib.RingTheory.Derivation.PartialDerivation.SecondOrderLPDE
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import PaperLib.RingTheory.Derivation.Ideal
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Determinant
import TauCeti.RingTheory.Derivation.Matrix

/-!
# Coupled $2 \times 2$ Symmetric Lyapunov–Christoffel Systems

This module formalizes the coupled symmetric $2 \times 2$ Lyapunov–Christoffel system arising in
the equivalence and constant-coefficient reducibility theory of second-order non-parabolic linear
partial differential equations in two commuting derivations, together with its congruence
differentiation laws, Wronskian determinant realizations, trace identities via Jacobi's formula,
and scale-free singular kernel analysis.

For an invertible symmetric matrix $M \in \mathrm{GL}_2(F)$, the inverse metric $H = M^{-1}$
transforms contravariantly along $g^T M g = \text{const}$ (equivalently $H = g C^{-1} g^T$), so
the coupled Lyapunov equations $N_i^T M + M N_i + M.\mathrm{map}\,d_i = 0$ ($i = 1, 2$) together
with the Jacobian row-coupling $(N_2)_{0 j} = (N_1)_{1 j}$ rewrite in terms of
$T_i = N_i H$ as $T_i + T_i^T = H.\mathrm{map}\,d_i$ with $(T_2)_{0 m} = (T_1)_{1 m}$. By the
Koszul–Levi-Civita identity, the unique solution is given explicitly by
$$(N_i)_{k j} = \frac{1}{2} \sum_{m = 0}^{1}
  \bigl(d_i(H_{k m}) + d_k(H_{i m}) - d_m(H_{i k})\bigr) M_{m j}, \qquad H = M^{-1}.$$

## Main definitions

- `PaperLib.Derivation.lyapunovChristoffelN1`, `PaperLib.Derivation.lyapunovChristoffelN2`:
  explicit Levi-Civita formulas (via the inverse metric $H = M^{-1}$) for the unique solution
  $(N_1, N_2)$ of the coupled symmetric Lyapunov system $N_i^T M + M N_i + M.\mathrm{map}\,d_i = 0$
  ($i = 1, 2$) with row-symmetry coupling $(N_2)_{0 j} = (N_1)_{1 j}$.

## Main results

- `PaperLib.Derivation.lyapunovChristoffel_iff`,
  `PaperLib.Derivation.lyapunovChristoffelN2_row_zero_eq`: existence, uniqueness, and row-coupling
  for the coupled symmetric Lyapunov–Christoffel system.
- `PaperLib.Derivation.map_transpose_mul_mul`,
  `PaperLib.Derivation.map_transpose_mul_mul_eq_zero_iff`: congruence differentiation law for
  $(g^T M g).\mathrm{map}\,D$ and equivalence with the Lyapunov equation for
  $N = (g.\mathrm{map}\,D) g^{-1}$.
- `PaperLib.Derivation.rightLogDeriv_apply_zero_zero`,
  `PaperLib.Derivation.rightLogDeriv_apply_zero_one`,
  `PaperLib.Derivation.rightLogDeriv_apply_one_zero`,
  `PaperLib.Derivation.rightLogDeriv_apply_one_one`,
  `PaperLib.Derivation.rightLogDeriv_row_coupling`,
  `PaperLib.Derivation.inv_det_mul_map_det_eq_trace_rightLogDeriv`: explicit Wronskian determinant
  formulas for all entries of $(g.\mathrm{map}\,d_i) g^{-1}$, Jacobian row-coupling, and the
  logarithmic-determinant trace identity via Jacobi's formula (`Derivation.leibniz_det`).
- `PaperLib.Derivation.map_smul_transpose_mul_mul`,
  `PaperLib.Derivation.map_smul_transpose_mul_mul_eq_zero_iff`,
  `PaperLib.Derivation.inv_mul_map_eq_neg_logDeriv_det_of_det_const`,
  `PaperLib.Derivation.inv_mul_map_eq_neg_logDeriv_det_of_smul_congr`,
  `PaperLib.Derivation.map_smul_transpose_mul_mul_eq_zero_iff_traceFree`,
  `PaperLib.Derivation.trace_inv_mul_traceFreeLyapunov_eq_zero`,
  `PaperLib.Derivation.exists_nonzero_kernel_traceFreeLyapunov`: scale-free congruence
  differentiation, logarithmic-derivative elimination of the scaling factor $h$, trace-free
  reduction under determinant constancy, vanishing trace identity for the trace-free Lyapunov
  operator, and an explicit nonzero row-symmetric kernel witness demonstrating singularity of the
  homogeneous trace-free system for every symmetric invertible $M$.

## References

- M. van der Put and M. F. Singer, *Galois Theory of Linear Differential Equations*,
  Grundlehren der mathematischen Wissenschaften, Springer, 2003,
  DOI: 10.1007/978-3-642-55750-7.
- I. Kaplansky, *An Introduction to Differential Algebra*, Hermann, 1957.
- M. Fels and P. J. Olver, *Moving Coframes: II. Regularization and Theoretical Foundations*,
  Acta Applicandae Mathematica (1999), DOI: 10.1023/a:1006195823000.
-/

public section

open scoped Matrix

namespace PaperLib.Derivation

section LyapunovChristoffel

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

/-- First matrix $N_1$ of the coupled symmetric $2 \times 2$ Lyapunov–Christoffel system for an
invertible symmetric metric $M \in \mathrm{GL}_2(F)$ and derivations $(d_1, d_2)$, expressed via
the Levi-Civita–Koszul formula on the inverse metric $H = M^{-1}$:
$$(N_1)_{k j} = \frac{1}{2} \sum_{m = 0}^{1}
  \bigl(d_1(H_{k m}) + d_k(H_{0 m}) - d_m(H_{0 k})\bigr) M_{m j}.$$ -/
noncomputable def lyapunovChristoffelN1 (d₁ d₂ : Derivation R F F)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  (Matrix.of fun k m ↦
    (2 : F)⁻¹ * (d₁ (M⁻¹ k m) + (if k = 0 then d₁ (M⁻¹ 0 m) else d₂ (M⁻¹ 0 m)) -
      (if m = 0 then d₁ (M⁻¹ 0 k) else d₂ (M⁻¹ 0 k)))) * M

/-- Second matrix $N_2$ of the coupled symmetric $2 \times 2$ Lyapunov–Christoffel system for an
invertible symmetric metric $M \in \mathrm{GL}_2(F)$ and derivations $(d_1, d_2)$, expressed via
the Levi-Civita–Koszul formula on the inverse metric $H = M^{-1}$:
$$(N_2)_{k j} = \frac{1}{2} \sum_{m = 0}^{1}
  \bigl(d_2(H_{k m}) + d_k(H_{1 m}) - d_m(H_{1 k})\bigr) M_{m j}.$$ -/
noncomputable def lyapunovChristoffelN2 (d₁ d₂ : Derivation R F F)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  (Matrix.of fun k m ↦
    (2 : F)⁻¹ * (d₂ (M⁻¹ k m) + (if k = 0 then d₁ (M⁻¹ 1 m) else d₂ (M⁻¹ 1 m)) -
      (if m = 0 then d₁ (M⁻¹ 1 k) else d₂ (M⁻¹ 1 k)))) * M

/-- Definitional unfolding of `PaperLib.Derivation.lyapunovChristoffelN1`. -/
theorem lyapunovChristoffelN1_def (d₁ d₂ : Derivation R F F) (M : Matrix (Fin 2) (Fin 2) F) :
    lyapunovChristoffelN1 d₁ d₂ M =
      (Matrix.of fun k m ↦
        (2 : F)⁻¹ * (d₁ (M⁻¹ k m) + (if k = 0 then d₁ (M⁻¹ 0 m) else d₂ (M⁻¹ 0 m)) -
          (if m = 0 then d₁ (M⁻¹ 0 k) else d₂ (M⁻¹ 0 k)))) * M := by
  rfl

/-- Definitional unfolding of `PaperLib.Derivation.lyapunovChristoffelN2`. -/
theorem lyapunovChristoffelN2_def (d₁ d₂ : Derivation R F F) (M : Matrix (Fin 2) (Fin 2) F) :
    lyapunovChristoffelN2 d₁ d₂ M =
      (Matrix.of fun k m ↦
        (2 : F)⁻¹ * (d₂ (M⁻¹ k m) + (if k = 0 then d₁ (M⁻¹ 1 m) else d₂ (M⁻¹ 1 m)) -
          (if m = 0 then d₁ (M⁻¹ 1 k) else d₂ (M⁻¹ 1 k)))) * M := by
  rfl

/-- Row-coupling identity `(lyapunovChristoffelN2 d₁ d₂ M) 0 j =
(lyapunovChristoffelN1 d₁ d₂ M) 1 j` for every symmetric matrix `M`. -/
theorem lyapunovChristoffelN2_row_zero_eq (d₁ d₂ : Derivation R F F)
    {M : Matrix (Fin 2) (Fin 2) F} (hMsym : Mᵀ = M) (j : Fin 2) :
    lyapunovChristoffelN2 d₁ d₂ M 0 j = lyapunovChristoffelN1 d₁ d₂ M 1 j := by
  have hHsym : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMsym]
  have hH10 : M⁻¹ 1 0 = M⁻¹ 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hHsym 0) 1
  simp only [lyapunovChristoffelN2_def, lyapunovChristoffelN1_def, Matrix.mul_apply,
    Matrix.of_apply, Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, hH10]
  ring

private lemma inv_fin2_entries {M : Matrix (Fin 2) (Fin 2) F} :
    M⁻¹ 0 0 = M 1 1 / M.det ∧ M⁻¹ 0 1 = -M 0 1 / M.det ∧
      M⁻¹ 1 0 = -M 1 0 / M.det ∧ M⁻¹ 1 1 = M 0 0 / M.det := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, Ring.inverse_eq_inv', div_eq_inv_mul]

private lemma map_nonsing_inv (D : Derivation R F F) {M : Matrix (Fin 2) (Fin 2) F}
    (hMdet : M.det ≠ 0) :
    M⁻¹.map D = -M⁻¹ * M.map D * M⁻¹ := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
  have h1 : (M * M⁻¹).map D = 0 := by
    rw [hMM]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Derivation.map_one_eq_zero]
  rw [_root_.Derivation.map_matrix_mul D M M⁻¹] at h1
  have h2 : M * M⁻¹.map D = -(M.map D * M⁻¹) := eq_neg_of_add_eq_zero_right h1
  calc M⁻¹.map D = (M⁻¹ * M) * M⁻¹.map D := by rw [hM'M, Matrix.one_mul]
    _ = M⁻¹ * (M * M⁻¹.map D) := by rw [Matrix.mul_assoc]
    _ = M⁻¹ * -(M.map D * M⁻¹) := by rw [h2]
    _ = -M⁻¹ * M.map D * M⁻¹ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private lemma lyapunov_eq_zero_iff_inv_metric (D : Derivation R F F)
    {M : Matrix (Fin 2) (Fin 2) F} (hMsym : Mᵀ = M) (hMdet : M.det ≠ 0)
    (N : Matrix (Fin 2) (Fin 2) F) :
    Nᵀ * M + M * N + M.map D = 0 ↔ N * M⁻¹ + (N * M⁻¹)ᵀ = M⁻¹.map D := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
  have hHsym : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMsym]
  have hT : (N * M⁻¹)ᵀ = M⁻¹ * Nᵀ := by rw [Matrix.transpose_mul, hHsym]
  have hmul : M⁻¹ * (Nᵀ * M + M * N + M.map D) * M⁻¹ =
      (N * M⁻¹ + (N * M⁻¹)ᵀ) - M⁻¹.map D := by
    rw [map_nonsing_inv D hMdet, hT]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hMM, Matrix.mul_one,
      Matrix.neg_mul, sub_neg_eq_add]
    rw [← Matrix.mul_assoc M⁻¹ M (N * M⁻¹), hM'M, Matrix.one_mul, add_comm (M⁻¹ * Nᵀ)]
  constructor
  · intro h
    have h0 : (N * M⁻¹ + (N * M⁻¹)ᵀ) - M⁻¹.map D = 0 := by
      rw [← hmul, h, Matrix.mul_zero, Matrix.zero_mul]
    exact sub_eq_zero.mp h0
  · intro h
    have h0 : M⁻¹ * (Nᵀ * M + M * N + M.map D) * M⁻¹ = 0 := by rw [hmul, h, sub_self]
    calc Nᵀ * M + M * N + M.map D
        = (M * M⁻¹) * (Nᵀ * M + M * N + M.map D) * (M⁻¹ * M) := by rw [hMM, hM'M]; simp
      _ = M * (M⁻¹ * (Nᵀ * M + M * N + M.map D) * M⁻¹) * M := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Existence and uniqueness of the coupled $2 \times 2$ symmetric Lyapunov–Christoffel system**:
for a symmetric invertible matrix `M` (`Mᵀ = M`, `M.det ≠ 0`) over a field with `2 ≠ 0`, a pair
`(N₁, N₂)` satisfies
$$N_1^T M + M N_1 + M.\mathrm{map}\,d_1 = 0, \qquad
  N_2^T M + M N_2 + M.\mathrm{map}\,d_2 = 0, \qquad
  (N_2)_{0 j} = (N_1)_{1 j}$$
if and only if `N₁ = lyapunovChristoffelN1 d₁ d₂ M` and `N₂ = lyapunovChristoffelN2 d₁ d₂ M`. -/
theorem lyapunovChristoffel_iff (h2 : (2 : F) ≠ 0) (d₁ d₂ : Derivation R F F)
    {M : Matrix (Fin 2) (Fin 2) F} (hMsym : Mᵀ = M) (hMdet : M.det ≠ 0)
    (N₁ N₂ : Matrix (Fin 2) (Fin 2) F) :
    (N₁ᵀ * M + M * N₁ + M.map d₁ = 0 ∧
      N₂ᵀ * M + M * N₂ + M.map d₂ = 0 ∧
      ∀ j : Fin 2, N₂ 0 j = N₁ 1 j) ↔
    (N₁ = lyapunovChristoffelN1 d₁ d₂ M ∧ N₂ = lyapunovChristoffelN2 d₁ d₂ M) := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
  have hHsym : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMsym]
  have hH10 : M⁻¹ 1 0 = M⁻¹ 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hHsym 0) 1
  set K₁ : Matrix (Fin 2) (Fin 2) F := Matrix.of fun k m ↦
    (2 : F)⁻¹ * (d₁ (M⁻¹ k m) + (if k = 0 then d₁ (M⁻¹ 0 m) else d₂ (M⁻¹ 0 m)) -
      (if m = 0 then d₁ (M⁻¹ 0 k) else d₂ (M⁻¹ 0 k)))
  set K₂ : Matrix (Fin 2) (Fin 2) F := Matrix.of fun k m ↦
    (2 : F)⁻¹ * (d₂ (M⁻¹ k m) + (if k = 0 then d₁ (M⁻¹ 1 m) else d₂ (M⁻¹ 1 m)) -
      (if m = 0 then d₁ (M⁻¹ 1 k) else d₂ (M⁻¹ 1 k)))
  rw [lyapunov_eq_zero_iff_inv_metric d₁ hMsym hMdet N₁,
    lyapunov_eq_zero_iff_inv_metric d₂ hMsym hMdet N₂]
  constructor
  · rintro ⟨hT1, hT2, hcoup⟩
    set T₁ : Matrix (Fin 2) (Fin 2) F := N₁ * M⁻¹
    set T₂ : Matrix (Fin 2) (Fin 2) F := N₂ * M⁻¹
    have hTcoup : ∀ m : Fin 2, T₂ 0 m = T₁ 1 m := fun m ↦ by
      simp only [T₁, T₂, Matrix.mul_apply, Fin.sum_univ_two, hcoup 0, hcoup 1]
    have h1_00 : 2 * T₁ 0 0 = d₁ (M⁻¹ 0 0) := by
      have h := congrFun (congrFun hT1 0) 0
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply] at h
      linear_combination h
    have h1_01 : T₁ 0 1 + T₁ 1 0 = d₁ (M⁻¹ 0 1) := by
      simpa [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply] using
        congrFun (congrFun hT1 0) 1
    have h1_11 : 2 * T₁ 1 1 = d₁ (M⁻¹ 1 1) := by
      have h := congrFun (congrFun hT1 1) 1
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply] at h
      linear_combination h
    have h2_00 : 2 * T₁ 1 0 = d₂ (M⁻¹ 0 0) := by
      have h := congrFun (congrFun hT2 0) 0
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply, hTcoup 0] at h
      linear_combination h
    have h2_01 : T₁ 1 1 + T₂ 1 0 = d₂ (M⁻¹ 0 1) := by
      simpa [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply, hTcoup 1] using
        congrFun (congrFun hT2 0) 1
    have h2_11 : 2 * T₂ 1 1 = d₂ (M⁻¹ 1 1) := by
      have h := congrFun (congrFun hT2 1) 1
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply] at h
      linear_combination h
    have hT1_eq : T₁ = K₁ := by
      ext k m
      fin_cases k <;> fin_cases m
      · simp only [Fin.isValue, Fin.zero_eta, K₁, Matrix.of_apply, ite_true]
        field_simp [h2]; linear_combination h1_00
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, K₁, Matrix.of_apply, ite_true,
          one_ne_zero, ite_false]
        field_simp [h2]; linear_combination 2 * h1_01 - h2_00
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, K₁, Matrix.of_apply, ite_true,
          one_ne_zero, ite_false, hH10]
        field_simp [h2]; linear_combination h2_00
      · simp only [Fin.isValue, Fin.mk_one, K₁, Matrix.of_apply, one_ne_zero, ite_false]
        field_simp [h2]; linear_combination h1_11
    have hT2_eq : T₂ = K₂ := by
      ext k m
      fin_cases k <;> fin_cases m
      · simp only [Fin.isValue, Fin.zero_eta, K₂, Matrix.of_apply, ite_true, hTcoup 0, hH10]
        field_simp [h2]; linear_combination h2_00
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, K₂, Matrix.of_apply, ite_true,
          one_ne_zero, ite_false, hTcoup 1, hH10]
        field_simp [h2]; linear_combination h1_11
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, K₂, Matrix.of_apply, ite_true,
          one_ne_zero, ite_false, hH10]
        field_simp [h2]; linear_combination 2 * h2_01 - h1_11
      · simp only [Fin.isValue, Fin.mk_one, K₂, Matrix.of_apply, one_ne_zero, ite_false]
        field_simp [h2]; linear_combination h2_11
    constructor
    · calc N₁ = N₁ * (M⁻¹ * M) := by rw [hM'M, Matrix.mul_one]
        _ = T₁ * M := by rw [Matrix.mul_assoc]
        _ = lyapunovChristoffelN1 d₁ d₂ M := by rw [hT1_eq]; rfl
    · calc N₂ = N₂ * (M⁻¹ * M) := by rw [hM'M, Matrix.mul_one]
        _ = T₂ * M := by rw [Matrix.mul_assoc]
        _ = lyapunovChristoffelN2 d₁ d₂ M := by rw [hT2_eq]; rfl
  · rintro ⟨rfl, rfl⟩
    have hK1M : lyapunovChristoffelN1 d₁ d₂ M * M⁻¹ = K₁ := by
      rw [lyapunovChristoffelN1_def, Matrix.mul_assoc, hMM, Matrix.mul_one]
    have hK2M : lyapunovChristoffelN2 d₁ d₂ M * M⁻¹ = K₂ := by
      rw [lyapunovChristoffelN2_def, Matrix.mul_assoc, hMM, Matrix.mul_one]
    refine ⟨?_, ?_, fun j ↦ lyapunovChristoffelN2_row_zero_eq d₁ d₂ hMsym j⟩
    · rw [hK1M]
      ext i j
      fin_cases i <;> fin_cases j <;>
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply,
            Matrix.transpose_apply, Matrix.map_apply, K₁, Matrix.of_apply, ite_true,
            one_ne_zero, ite_false, hH10]
          field_simp [h2]; ring
    · rw [hK2M]
      ext i j
      fin_cases i <;> fin_cases j <;>
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.add_apply,
            Matrix.transpose_apply, Matrix.map_apply, K₂, Matrix.of_apply, ite_true,
            one_ne_zero, ite_false, hH10]
          field_simp [h2]; ring

/-! ### Congruence differentiation and Wronskian determinant formulas -/

private lemma gl2_congr_eq_zero_iff (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (X : Matrix (Fin 2) (Fin 2) F) : g.1ᵀ * X * g.1 = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hgt : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)ᵀ * g.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul]; simp
    calc X = 1 * X * 1 := by simp
      _ = ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)ᵀ * g.1ᵀ) * X *
          (g.1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by rw [hgt]; simp
      _ = (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)ᵀ * (g.1ᵀ * X * g.1) *
          (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl; simp

/-- Differentiation of a congruence $g^T M g$ along any derivation `D`:
$$(g^T M g).\mathrm{map}\,D =
  g^T \bigl(((g.\mathrm{map}\,D) g^{-1})^T M + M ((g.\mathrm{map}\,D) g^{-1}) +
  M.\mathrm{map}\,D\bigr) g.$$ -/
theorem map_transpose_mul_mul (D : Derivation R F F) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (M : Matrix (Fin 2) (Fin 2) F) :
    (g.1ᵀ * M * g.1).map D =
      g.1ᵀ * ((g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))ᵀ * M +
        M * (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) + M.map D) * g.1 := by
  have hright : (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) * g.1 = g.1.map D := by
    rw [Matrix.mul_assoc]; simp
  have hleft : g.1ᵀ * (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))ᵀ = g.1ᵀ.map D := by
    rw [← Matrix.transpose_mul, hright]
    ext i j; simp [Matrix.map_apply, Matrix.transpose_apply]
  rw [_root_.Derivation.map_matrix_mul D (g.1ᵀ * M) g.1, _root_.Derivation.map_matrix_mul D g.1ᵀ M]
  simp only [Matrix.add_mul, Matrix.mul_add]
  have h1 : g.1ᵀ * ((g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))ᵀ * M) * g.1 =
      g.1ᵀ.map D * M * g.1 := by
    rw [← Matrix.mul_assoc g.1ᵀ, hleft]
  have h2 : g.1ᵀ * (M * (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))) * g.1 =
      g.1ᵀ * M * g.1.map D := by
    rw [Matrix.mul_assoc g.1ᵀ M, Matrix.mul_assoc g.1ᵀ, Matrix.mul_assoc M, hright,
      ← Matrix.mul_assoc g.1ᵀ M]
  rw [h1, h2, add_assoc, add_comm (g.1ᵀ * M.map D * g.1), ← add_assoc]

/-- Equivalence between vanishing of `(g.1ᵀ * M * g.1).map D` and the Lyapunov equation for
`(g.1.map D) * g⁻¹`. -/
theorem map_transpose_mul_mul_eq_zero_iff (D : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) (M : Matrix (Fin 2) (Fin 2) F) :
    (g.1ᵀ * M * g.1).map D = 0 ↔
      (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))ᵀ * M +
        M * (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) + M.map D = 0 := by
  rw [map_transpose_mul_mul D g M, gl2_congr_eq_zero_iff]

/-- Wronskian determinant formula for the `(0, 0)` entry of `(g.1.map D) * g⁻¹`:
`((g.1.map D) * g⁻¹) 0 0 = g.1.det⁻¹ * (D (g.1 0 0) * g.1 1 1 - D (g.1 0 1) * g.1 1 0)`. -/
theorem rightLogDeriv_apply_zero_zero (D : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) 0 0 =
      g.1.det⁻¹ * (D (g.1 0 0) * g.1 1 1 - D (g.1 0 1) * g.1 1 0) := by
  have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) = g.1⁻¹ := Matrix.coe_units_inv g
  obtain ⟨hi00, _, hi10, _⟩ := inv_fin2_entries (M := g.1)
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply, hinv, hi00, hi10]
  ring

/-- Wronskian determinant formula for the `(0, 1)` entry of `(g.1.map D) * g⁻¹`:
`((g.1.map D) * g⁻¹) 0 1 = g.1.det⁻¹ * (g.1 0 0 * D (g.1 0 1) - g.1 0 1 * D (g.1 0 0))`. -/
theorem rightLogDeriv_apply_zero_one (D : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) 0 1 =
      g.1.det⁻¹ * (g.1 0 0 * D (g.1 0 1) - g.1 0 1 * D (g.1 0 0)) := by
  have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) = g.1⁻¹ := Matrix.coe_units_inv g
  obtain ⟨_, hi01, _, hi11⟩ := inv_fin2_entries (M := g.1)
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply, hinv, hi01, hi11]
  ring

/-- Wronskian determinant formula for the `(1, 0)` entry of `(g.1.map D) * g⁻¹`:
`((g.1.map D) * g⁻¹) 1 0 = g.1.det⁻¹ * (D (g.1 1 0) * g.1 1 1 - D (g.1 1 1) * g.1 1 0)`. -/
theorem rightLogDeriv_apply_one_zero (D : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) 1 0 =
      g.1.det⁻¹ * (D (g.1 1 0) * g.1 1 1 - D (g.1 1 1) * g.1 1 0) := by
  have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) = g.1⁻¹ := Matrix.coe_units_inv g
  obtain ⟨hi00, _, hi10, _⟩ := inv_fin2_entries (M := g.1)
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply, hinv, hi00, hi10]
  ring

/-- Wronskian determinant formula for the `(1, 1)` entry of `(g.1.map D) * g⁻¹`:
`((g.1.map D) * g⁻¹) 1 1 = g.1.det⁻¹ * (g.1 0 0 * D (g.1 1 1) - g.1 0 1 * D (g.1 1 0))`. -/
theorem rightLogDeriv_apply_one_one (D : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) 1 1 =
      g.1.det⁻¹ * (g.1 0 0 * D (g.1 1 1) - g.1 0 1 * D (g.1 1 0)) := by
  have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) = g.1⁻¹ := Matrix.coe_units_inv g
  obtain ⟨_, hi01, _, hi11⟩ := inv_fin2_entries (M := g.1)
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.map_apply, hinv, hi01, hi11]
  ring

/-- Row-coupling of right logarithmic derivatives under Jacobian integrability: when
`d₁ (g.1 1 0) = d₂ (g.1 0 0)` and `d₁ (g.1 1 1) = d₂ (g.1 0 1)`, the zeroth row of
`(g.1.map d₂) * g⁻¹` equals the first row of `(g.1.map d₁) * g⁻¹`. -/
theorem rightLogDeriv_row_coupling (d₁ d₂ : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (hjac₀ : d₁ (g.1 1 0) = d₂ (g.1 0 0)) (hjac₁ : d₁ (g.1 1 1) = d₂ (g.1 0 1)) (j : Fin 2) :
    (g.1.map d₂ * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) 0 j =
      (g.1.map d₁ * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) 1 j := by
  fin_cases j
  · rw [Fin.zero_eta, rightLogDeriv_apply_zero_zero, rightLogDeriv_apply_one_zero, hjac₀, hjac₁]
  · rw [Fin.mk_one, rightLogDeriv_apply_zero_one, rightLogDeriv_apply_one_one, hjac₀, hjac₁]

/-- **Logarithmic determinant trace identity** via Jacobi's formula (`Derivation.leibniz_det`):
$$(\det g)^{-1} D(\det g) = \mathrm{tr}\bigl((g.\mathrm{map}\,D) g^{-1}\bigr).$$ -/
theorem inv_det_mul_map_det_eq_trace_rightLogDeriv (D : Derivation R F F)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) :
    g.1.det⁻¹ * D g.1.det = (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)).trace := by
  have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F) = g.1.det⁻¹ • g.1.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [_root_.Derivation.leibniz_det D g.1, Matrix.trace_mul_comm g.1.adjugate (g.1.map D),
    hinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-! ### Scale-free (singular / $\gamma_0 = 0$) Lyapunov system -/

/-- Differentiation of a scaled congruence $h \cdot (g^T M g)$ along `D` when `h ≠ 0`. -/
theorem map_smul_transpose_mul_mul (D : Derivation R F F) {h : F} (hh : h ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) (M : Matrix (Fin 2) (Fin 2) F) :
    (h • (g.1ᵀ * M * g.1)).map D =
      h • (g.1ᵀ * ((g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))ᵀ * M +
        M * (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) +
        (M.map D + (h⁻¹ * D h) • M)) * g.1) := by
  have hsmul : (h • (g.1ᵀ * M * g.1)).map D =
      D h • (g.1ᵀ * M * g.1) + h • (g.1ᵀ * M * g.1).map D := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D.leibniz]
    ring
  have hdh : D h • (g.1ᵀ * M * g.1) = h • (g.1ᵀ * ((h⁻¹ * D h) • M) * g.1) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel_left₀ hh]
  rw [hsmul, map_transpose_mul_mul D g M, hdh, ← smul_add]
  congr 1
  simp only [Matrix.add_mul, Matrix.mul_add]
  rw [add_comm (g.1ᵀ * ((h⁻¹ * D h) • M) * g.1), add_assoc]

/-- Equivalence between `(h • (g.1ᵀ * M * g.1)).map D = 0` and the scaled Lyapunov equation
for `h ≠ 0`. -/
theorem map_smul_transpose_mul_mul_eq_zero_iff (D : Derivation R F F) {h : F} (hh : h ≠ 0)
    (g : Matrix.GeneralLinearGroup (Fin 2) F) (M : Matrix (Fin 2) (Fin 2) F) :
    (h • (g.1ᵀ * M * g.1)).map D = 0 ↔
      (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))ᵀ * M +
        M * (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) +
        (M.map D + (h⁻¹ * D h) • M) = 0 := by
  rw [map_smul_transpose_mul_mul D hh g M, smul_eq_zero, or_iff_right hh, gl2_congr_eq_zero_iff]

/-- Logarithmic-derivative elimination of the scaling factor `h` under determinant constancy:
if `D (h ^ 2 * g.1.det ^ 2 * M.det) = 0` for `h ≠ 0`, invertible `M`, and `2 ≠ 0`, then
$$h^{-1} D h = -\bigl((\det g)^{-1} D(\det g) + (2 \det M)^{-1} D(\det M)\bigr).$$ -/
theorem inv_mul_map_eq_neg_logDeriv_det_of_det_const (h2 : (2 : F) ≠ 0) (D : Derivation R F F)
    {h : F} (hh : h ≠ 0) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    {M : Matrix (Fin 2) (Fin 2) F} (hMdet : M.det ≠ 0)
    (hdet_const : D (h ^ 2 * g.1.det ^ 2 * M.det) = 0) :
    h⁻¹ * D h = -(g.1.det⁻¹ * D g.1.det + (2 * M.det)⁻¹ * D M.det) := by
  have hdet_g : g.1.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  rw [sq, sq, D.leibniz, D.leibniz, D.leibniz, D.leibniz] at hdet_const
  simp only [smul_eq_mul] at hdet_const
  have hscaled : h * g.1.det * (2 * M.det) * (h⁻¹ * D h) =
      h * g.1.det * (2 * M.det) * -(g.1.det⁻¹ * D g.1.det + (2 * M.det)⁻¹ * D M.det) := by
    field_simp [h2, hh, hdet_g, hMdet]
    have hmul : h * g.1.det * (2 * M.det * g.1.det * D h + 2 * M.det * h * D g.1.det +
        h * g.1.det * D M.det) = 0 := by linear_combination hdet_const
    have hlin := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hh hdet_g)
    linear_combination hlin
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hh hdet_g) (mul_ne_zero h2 hMdet)) hscaled

/-- Logarithmic-derivative elimination of the scaling factor `h`: if `h • (g.1ᵀ * M * g.1)` is
`D`-constant for `h ≠ 0`, invertible `M`, and `2 ≠ 0`, then
$$h^{-1} D h = -\bigl((\det g)^{-1} D(\det g) + (2 \det M)^{-1} D(\det M)\bigr).$$ -/
theorem inv_mul_map_eq_neg_logDeriv_det_of_smul_congr (h2 : (2 : F) ≠ 0) (D : Derivation R F F)
    {h : F} (hh : h ≠ 0) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    {M : Matrix (Fin 2) (Fin 2) F} (hMdet : M.det ≠ 0)
    (hconst : (h • (g.1ᵀ * M * g.1)).map D = 0) :
    h⁻¹ * D h = -(g.1.det⁻¹ * D g.1.det + (2 * M.det)⁻¹ * D M.det) := by
  have hdet_eq : (h • (g.1ᵀ * M * g.1)).det = h ^ 2 * g.1.det ^ 2 * M.det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hdet_const : D (h ^ 2 * g.1.det ^ 2 * M.det) = 0 := by
    rw [← hdet_eq, _root_.Derivation.leibniz_det D, hconst, Matrix.mul_zero, Matrix.trace_zero]
  exact inv_mul_map_eq_neg_logDeriv_det_of_det_const h2 D hh g hMdet hdet_const

/-- Trace-free equivalence for a scaled congruence under determinant constancy: when
`D (h ^ 2 * g.1.det ^ 2 * M.det) = 0` for `h ≠ 0`, invertible `M`, and `2 ≠ 0`, vanishing of
`(h • (g.1ᵀ * M * g.1)).map D` is equivalent to the trace-free Lyapunov equation
$$L_D(g)^T M + M L_D(g) + D(M) - \bigl((\det g)^{-1} D(\det g) +
  (2 \det M)^{-1} D(\det M)\bigr) M = 0.$$ -/
theorem map_smul_transpose_mul_mul_eq_zero_iff_traceFree (h2 : (2 : F) ≠ 0)
    (D : Derivation R F F) {h : F} (hh : h ≠ 0) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    {M : Matrix (Fin 2) (Fin 2) F} (hMdet : M.det ≠ 0)
    (hdet_const : D (h ^ 2 * g.1.det ^ 2 * M.det) = 0) :
    (h • (g.1ᵀ * M * g.1)).map D = 0 ↔
      (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F))ᵀ * M +
        M * (g.1.map D * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) F)) + M.map D -
        (g.1.det⁻¹ * D g.1.det + (2 * M.det)⁻¹ * D M.det) • M = 0 := by
  rw [map_smul_transpose_mul_mul_eq_zero_iff D hh g M,
    inv_mul_map_eq_neg_logDeriv_det_of_det_const h2 D hh g hMdet hdet_const,
    neg_smul, ← sub_eq_add_neg, add_sub_assoc]

/-- Trace vanishing identity for the homogeneous trace-free Lyapunov operator: for every
invertible `2 × 2` matrix `M` and every `X`,
$$\mathrm{tr}\bigl(M^{-1}(X^T M + M X - \mathrm{tr}(X) \cdot M)\bigr) = 0.$$ -/
theorem trace_inv_mul_traceFreeLyapunov_eq_zero {M : Matrix (Fin 2) (Fin 2) F} (hMdet : M.det ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) F) :
    (M⁻¹ * (Xᵀ * M + M * X - X.trace • M)).trace = 0 := by
  have hM'M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet)
  have hMM' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)
  have h1 : (M⁻¹ * (Xᵀ * M)).trace = X.trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle M⁻¹ Xᵀ M, hMM', Matrix.one_mul,
      Matrix.trace_transpose]
  have h2 : (M⁻¹ * (M * X)).trace = X.trace := by
    rw [← Matrix.mul_assoc, hM'M, Matrix.one_mul]
  have h3 : (M⁻¹ * (X.trace • M)).trace = 2 * X.trace := by
    rw [Matrix.mul_smul, hM'M, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat, mul_comm]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, h1, h2, h3]
  ring

/-- **Singularity of the homogeneous trace-free Lyapunov system**: for every symmetric invertible
`2 × 2` matrix `M` over a field with `2 ≠ 0`, there exists a nonzero row-symmetric pair
`(X₁, X₂) ≠ (0, 0)` satisfying $X_i^T M + M X_i - \mathrm{tr}(X_i) \cdot M = 0$ ($i = 1, 2$) and
$(X_2)_{0 j} = (X_1)_{1 j}$. -/
theorem exists_nonzero_kernel_traceFreeLyapunov (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) F} (hMsym : Mᵀ = M) (hMdet : M.det ≠ 0) :
    ∃ X₁ X₂ : Matrix (Fin 2) (Fin 2) F,
      (X₁ ≠ 0 ∨ X₂ ≠ 0) ∧
      X₁ᵀ * M + M * X₁ - X₁.trace • M = 0 ∧
      X₂ᵀ * M + M * X₂ - X₂.trace • M = 0 ∧
      ∀ j : Fin 2, X₂ 0 j = X₁ 1 j := by
  have h10 : M 1 0 = M 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hMsym 0) 1
  let X₁ : Matrix (Fin 2) (Fin 2) F := M 1 1 • (1 : Matrix (Fin 2) (Fin 2) F)
  let X₂ : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => M 1 1 | 1, 0 => -M 0 0 | 1, 1 => -(2 * M 0 1)
  refine ⟨X₁, X₂, ?_, ?_, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    obtain ⟨hX1, hX2⟩ := hzero
    have hM11 : M 1 1 = 0 := by simpa [X₁] using congrFun (congrFun hX1 0) 0
    have hM01 : M 0 1 = 0 := by
      have h := congrFun (congrFun hX2 1) 1
      simp only [X₂, Matrix.of_apply, Matrix.zero_apply, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    apply hMdet
    rw [Matrix.det_fin_two, h10, hM11, hM01]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, X₁, Matrix.sub_apply, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.zero_apply,
          Matrix.trace_fin_two, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul,
          ite_true, one_ne_zero, zero_ne_one, ite_false]
        ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, X₂, Matrix.sub_apply, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.zero_apply,
          Matrix.trace_fin_two, Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul, h10]
        ring
  · intro j; fin_cases j <;> simp [X₁, X₂]

end LyapunovChristoffel

-- Internal non-vacuity checks over `RatFunc ℚ`

section NontrivialWitnesses

open scoped nonZeroDivisors Polynomial

private noncomputable def ratFuncDeriv : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  _root_.Derivation.localization (nonZeroDivisors ℚ[X]) (RatFunc ℚ) Polynomial.derivative'

private lemma ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc ℚ) = 1 := by
  have hX : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := rfl
  rw [hX, ratFuncDeriv, _root_.Derivation.localization_algebraMap]
  simp

private lemma ratFuncDeriv_C (q : ℚ) : ratFuncDeriv (RatFunc.C q) = 0 := by
  have hC : (RatFunc.C q : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q) := rfl
  rw [hC, ratFuncDeriv, _root_.Derivation.localization_algebraMap]
  simp

private lemma ratFunc_X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg ratFuncDeriv h
  rw [ratFuncDeriv_X, map_zero] at h1
  exact one_ne_zero h1

private lemma ratFunc_X_add_one_ne_zero : (RatFunc.X + 1 : RatFunc ℚ) ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) = -1 := eq_neg_of_add_eq_zero_left h
  have h1 := congrArg ratFuncDeriv hX
  rw [ratFuncDeriv_X, map_neg, _root_.Derivation.map_one_eq_zero, neg_zero] at h1
  exact one_ne_zero h1

-- Internal non-vacuity check over `RatFunc ℚ` (using `Derivation.localization` of
-- `Polynomial.derivative'`) for non-parabolic LPDE transformation.
private theorem exists_nontrivial_nonparabolic_transform_ratFunc :
    ∃ (d₁ d₂ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (V : SecondOrderLPDE (RatFunc ℚ))
      (h : RatFunc ℚ) (g : Matrix.GeneralLinearGroup (Fin 2) (RatFunc ℚ)),
      (∀ u, d₁ (d₂ u) = d₂ (d₁ u)) ∧
      d₁ (g.1 1 0) = d₂ (g.1 0 0) ∧ d₁ (g.1 1 1) = d₂ (g.1 0 1) ∧
      h ≠ 0 ∧ V.discriminant ≠ 0 ∧ auxC d₁ d₂ V ≠ 0 ∧ auxGamma d₁ d₂ V ≠ 0 ∧
      (transformLPDE d₁ d₂ h g.1 V).discriminant = h ^ 2 * g.1.det ^ 2 * V.discriminant := by
  let x : RatFunc ℚ := RatFunc.X
  let d₁ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) := ratFuncDeriv
  let d₂ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) := ratFuncDeriv
  let V : SecondOrderLPDE (RatFunc ℚ) :=
    { A := 1, B := 0, C := -1, a := 0, b := x, c := 1 }
  let gM : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  have hgdet : gM.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [gM, Matrix.of_apply, mul_one, mul_zero, sub_zero]
    exact two_ne_zero
  let g : Matrix.GeneralLinearGroup (Fin 2) (RatFunc ℚ) :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero gM hgdet
  have hD : V.discriminant = 4 := by simp [V, SecondOrderLPDE.discriminant_def]
  have hA : auxA d₁ d₂ V = 0 := by
    simp [V, auxA_def, d₁, d₂, _root_.Derivation.map_one_eq_zero, map_neg]
  have hB : auxB d₁ d₂ V = 2 * x := by
    simp [V, auxB_def, d₁, d₂, _root_.Derivation.map_one_eq_zero, map_neg]
  have hAD : auxAOverD d₁ d₂ V = 0 := by rw [auxAOverD_def, hA, zero_div]
  have hBD : auxBOverD d₁ d₂ V = x / 2 := by rw [auxBOverD_def, hB, hD]; ring
  have hinv2 : d₁ (2 : RatFunc ℚ)⁻¹ = 0 := by
    have : (2 : RatFunc ℚ)⁻¹ = RatFunc.C (2⁻¹ : ℚ) := by simp
    rw [this]; exact ratFuncDeriv_C _
  have hD0 : auxD0 d₁ d₂ V = -(2 : RatFunc ℚ)⁻¹ := by
    rw [auxD0_def, hAD, hBD, map_zero, zero_sub, div_eq_mul_inv, d₁.leibniz,
      show d₁ x = 1 from ratFuncDeriv_X, hinv2]
    simp [smul_eq_mul]
  have hC : auxC d₁ d₂ V = 1 := by
    rw [auxC_def, hD0, hD]; norm_num
  refine ⟨d₁, d₂, V, x + 1, g, fun _ ↦ rfl, ?_, ?_, ratFunc_X_add_one_ne_zero, ?_, ?_, ?_,
    discriminant_transformLPDE d₁ d₂ (x + 1) g.1 V⟩
  · simp [g, gM, d₁, d₂]
  · simp [g, gM, d₁, d₂]
  · rw [hD]; norm_num
  · rw [hC]; exact one_ne_zero
  · have hC1 : auxC1 d₁ d₂ V = 0 := by rw [auxC1_def, hC, _root_.Derivation.map_one_eq_zero]; simp
    have hC2 : auxC2 d₁ d₂ V = 0 := by rw [auxC2_def, hC, _root_.Derivation.map_one_eq_zero]; simp
    rw [auxGamma_def, hC1, hC2]
    simp [V]

-- Internal non-vacuity check over `RatFunc ℚ` for the coupled Lyapunov–Christoffel system
-- on a non-constant symmetric invertible metric `diag(X, 1)`.
private theorem exists_nontrivial_lyapunovChristoffel_ratFunc :
    ∃ (d₁ d₂ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (M : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)),
      Mᵀ = M ∧ M.det ≠ 0 ∧ M.map d₁ ≠ 0 ∧
      (lyapunovChristoffelN1 d₁ d₂ M)ᵀ * M + M * lyapunovChristoffelN1 d₁ d₂ M + M.map d₁ = 0 ∧
      (lyapunovChristoffelN2 d₁ d₂ M)ᵀ * M + M * lyapunovChristoffelN2 d₁ d₂ M + M.map d₂ = 0 ∧
      lyapunovChristoffelN1 d₁ d₂ M ≠ 0 := by
  let x : RatFunc ℚ := RatFunc.X
  let d₁ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) := ratFuncDeriv
  let d₂ : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) := 0
  let M : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => x | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
  have hMsym : Mᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [M] using ratFunc_X_ne_zero
  have hsol := (lyapunovChristoffel_iff two_ne_zero d₁ d₂ hMsym hMdet
    (lyapunovChristoffelN1 d₁ d₂ M) (lyapunovChristoffelN2 d₁ d₂ M)).mpr ⟨rfl, rfl⟩
  have hMmap : M.map d₁ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.map_apply, Matrix.zero_apply, M, Matrix.of_apply, d₁, x] at h00
    rw [ratFuncDeriv_X] at h00
    exact one_ne_zero h00
  have hN1_ne : lyapunovChristoffelN1 d₁ d₂ M ≠ 0 := by
    intro h0
    have hL := hsol.1
    rw [h0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, zero_add] at hL
    exact hMmap hL
  exact ⟨d₁, d₂, M, hMsym, hMdet, hMmap, hsol.1, hsol.2.1, hN1_ne⟩

end NontrivialWitnesses

end PaperLib.Derivation
