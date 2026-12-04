/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Entrywise `2 × 2` Operator-Norm Bounds and Spectral Radius of Sums in C⋆-Algebras

This module develops Euclidean (`ℓ²`) operator-norm monotonicity and closed-form formulas for
`2 × 2` symmetric matrices with nonnegative diagonal entries, together with unitization-based
spectral radius identities and the Abu-Omar–Kittaneh / Zamani spectral radius sum inequality in
possibly non-unital complex C⋆-algebras. All results are proved unconditionally under standard Lean
axioms:

1. **Entrywise operator-norm domination and `2 × 2` symmetric operator norm**:
   domination `‖A‖ ≤ ‖B.map Complex.ofReal‖` whenever `‖A i j‖ ≤ B i j`, entrywise monotonicity on
   `n × n` and `2 × 2` nonnegative matrices, the exact closed form
   `‖![![p, c], ![c, q]]‖ = (p + q + √((p - q)² + 4 c²)) / 2` for `p, q ≥ 0`, and the upper bound
   `≤ p + q` (with equality iff `d = 4 p q`) for off-diagonal entry `(1 / 2) √d` when `d ≤ 4 p q`.
2. **Non-unital C⋆-algebra spectral radius APIs**: transfer from `Unitization ℂ B` of the norm
   bound `spectralRadius ℂ a ≤ ‖a‖₊`, finiteness, and isometric equality
   `spectralRadius ℂ a = ‖a‖₊` for normal and self-adjoint elements.
3. **Spectral radius sum inequality and closed-form/symmetrized corollaries**:
   for any `a, b` in a non-unital C⋆-algebra `B`, `spectralRadius ℂ (a + b)` is bounded by the
   `ℓ²` operator norm of `![![‖a‖, √‖a * b‖], ![√‖a * b‖, ‖b‖]]`, which equals
   `(‖a‖ + ‖b‖ + √((‖a‖ - ‖b‖)² + 4 ‖a * b‖)) / 2 ≤ ‖a‖ + ‖b‖`, yielding the symmetrized bound
   with `min ‖a * b‖ ‖b * a‖`, the operator-norm bound when `a + b` is normal, and a concrete
   strict-improvement benchmark in `M₂(ℂ)`.

## Main results

* `PaperLib.Matrix.l2_opNorm_le_of_norm_le_nonneg`, `PaperLib.Matrix.l2_opNorm_mono_of_nonneg`,
  `PaperLib.Matrix.l2_opNorm_fin_two_mono_of_nonneg`
* `PaperLib.Matrix.l2_opNorm_fin_two_symm_of_nonneg`,
  `PaperLib.Matrix.l2_opNorm_fin_two_symm_half_sqrt_of_nonneg`,
  `PaperLib.Matrix.l2_opNorm_fin_two_symm_half_sqrt_le_add`,
  `PaperLib.Matrix.l2_opNorm_fin_two_symm_half_sqrt_eq_add_iff`
* `PaperLib.CStarAlgebra.spectralRadius_le_nnNorm`, `PaperLib.CStarAlgebra.spectralRadius_lt_top`,
  `PaperLib.CStarAlgebra.spectralRadius_ne_top`,
  `PaperLib.CStarAlgebra.toReal_spectralRadius_le_norm`,
  `PaperLib.IsStarNormal.spectralRadius_eq_nnnorm_of_nonUnital`,
  `PaperLib.IsStarNormal.toReal_spectralRadius_complex_eq_norm_of_nonUnital`,
  `PaperLib.IsSelfAdjoint.spectralRadius_eq_nnnorm_of_nonUnital`,
  `PaperLib.IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm_of_nonUnital`
* `PaperLib.CStarAlgebra.spectralRadius_add_le_ofReal_l2_opNorm_fin_two`,
  `PaperLib.CStarAlgebra.toReal_spectralRadius_add_le_l2_opNorm_fin_two`,
  `PaperLib.CStarAlgebra.l2_opNorm_spectralRadius_matrix_eq`,
  `PaperLib.CStarAlgebra.l2_opNorm_spectralRadius_matrix_le_add_norm`,
  `PaperLib.CStarAlgebra.toReal_spectralRadius_add_le_half_add_sqrt`,
  `PaperLib.CStarAlgebra.toReal_spectralRadius_add_le_symm_min`,
  `PaperLib.CStarAlgebra.norm_add_le_l2_opNorm_fin_two_of_isStarNormal`,
  `PaperLib.CStarAlgebra.spectralRadius_add_fin_two_strict_lt`

## References

* Rajendra Bhatia and Fuad Kittaneh, *Norm inequalities for partitioned operators and an
  application*, Mathematische Annalen 287 (1990), no. 1, 719–726,
  `doi:10.1007/bf01446925`.
* Fuad Kittaneh, *Spectral radius inequalities for Hilbert space operators*, Proceedings of the
  American Mathematical Society 134 (2005), no. 2, 385–390,
  `doi:10.1090/s0002-9939-05-07796-8`.
-/

public section

open Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal NNReal

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Entrywise operator-norm domination and closed-form `2 × 2` symmetric operator norm -/

/-- Entrywise modulus domination `‖A i j‖ ≤ B i j` of a complex square matrix `A` by a real square
matrix `B` implies domination in the Euclidean (`ℓ²`) operator norm. -/
theorem l2_opNorm_le_of_norm_le_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n ℂ} {B : _root_.Matrix n n ℝ} (hAB : ∀ i j, ‖A i j‖ ≤ B i j) :
    ‖A‖ ≤ ‖B.map Complex.ofReal‖ := by
  have hB (i : n) (j : n) : 0 ≤ B i j := (norm_nonneg (A i j)).trans (hAB i j)
  let TA := toEuclideanCLM (n := n) (𝕜 := ℂ) A
  let TB := toEuclideanCLM (n := n) (𝕜 := ℂ) (B.map Complex.ofReal)
  rw [← l2_opNorm_toEuclideanCLM, ← l2_opNorm_toEuclideanCLM]
  refine TA.opNorm_le_bound (norm_nonneg TB) fun x ↦ ?_
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ (‖x.ofLp j‖ : ℂ)
  have hv_norm : ‖v‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [v]
  have hTA_le_TB : ‖TA x‖ ≤ ‖TB v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
    have hrowA : ‖(TA x).ofLp i‖ ≤ ∑ j, B i j * ‖x.ofLp j‖ := by
      rw [ofLp_toEuclideanCLM, mulVec, dotProduct]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hAB i j) (norm_nonneg _)
    have hrowB : ‖(TB v).ofLp i‖ = ∑ j, B i j * ‖x.ofLp j‖ := by
      have hsum_nonneg : 0 ≤ ∑ j, B i j * ‖x.ofLp j‖ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (norm_nonneg _)
      have hcast : (TB v).ofLp i = ((∑ j, B i j * ‖x.ofLp j‖ : ℝ) : ℂ) := by
        simp [TB, v, mulVec, dotProduct]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
    exact hrowB ▸ hrowA
  exact hTA_le_TB.trans ((TB.le_opNorm v).trans_eq (by rw [hv_norm]))

/-- Entrywise monotonicity of the Euclidean (`ℓ²`) operator norm for square matrices with
nonnegative real entries viewed over `ℂ`. -/
theorem l2_opNorm_mono_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : _root_.Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ‖A.map Complex.ofReal‖ ≤ ‖B.map Complex.ofReal‖ :=
  l2_opNorm_le_of_norm_le_nonneg fun i j ↦ by
    rw [map_apply, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
    exact hAB i j

/-- Entrywise monotonicity of the Euclidean (`ℓ²`) operator norm for `2 × 2` matrices with
nonnegative real entries viewed over `ℂ`. -/
theorem l2_opNorm_fin_two_mono_of_nonneg {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hd₁ : 0 ≤ d₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    ‖_root_.Matrix.of ![![(a₁ : ℂ), (b₁ : ℂ)], ![(c₁ : ℂ), (d₁ : ℂ)]]‖ ≤
      ‖_root_.Matrix.of ![![(a₂ : ℂ), (b₂ : ℂ)], ![(c₂ : ℂ), (d₂ : ℂ)]]‖ := by
  let B : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![a₂, b₂], ![c₂, d₂]]
  have hBmap : B.map Complex.ofReal =
      _root_.Matrix.of ![![(a₂ : ℂ), (b₂ : ℂ)], ![(c₂ : ℂ), (d₂ : ℂ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hBmap]
  refine l2_opNorm_le_of_norm_le_nonneg fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · change ‖(a₁ : ℂ)‖ ≤ a₂; simpa [abs_of_nonneg ha₁] using ha
  · change ‖(b₁ : ℂ)‖ ≤ b₂; simpa [abs_of_nonneg hb₁] using hb
  · change ‖(c₁ : ℂ)‖ ≤ c₂; simpa [abs_of_nonneg hc₁] using hc
  · change ‖(d₁ : ℂ)‖ ≤ d₂; simpa [abs_of_nonneg hd₁] using hd

/-- Closed-form Euclidean (`ℓ²`) operator norm of a symmetric real `2 × 2` matrix with nonnegative
diagonal entries `p, q ≥ 0` and arbitrary real off-diagonal entry `c`. -/
theorem l2_opNorm_fin_two_symm_of_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (c : ℝ) :
    ‖_root_.Matrix.of ![![(p : ℂ), (c : ℂ)], ![(c : ℂ), (q : ℂ)]]‖ =
      (p + q + √((p - q) ^ 2 + 4 * c ^ 2)) / 2 := by
  let M : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
    _root_.Matrix.of ![![(p : ℂ), (c : ℂ)], ![(c : ℂ), (q : ℂ)]]
  let s : ℝ := √((p - q) ^ 2 + 4 * c ^ 2)
  let lam : ℝ := (p + q + s) / 2
  have hs_sq : s ^ 2 = (p - q) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_nonneg : 0 ≤ lam := by positivity
  have hpq_le : p - q ≤ s := calc
    p - q ≤ |p - q| := le_abs_self _
    _ = √((p - q) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ s := Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hqp_le : q - p ≤ s := calc
    q - p ≤ |q - p| := le_abs_self _
    _ = √((q - p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ s := Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have hp_le : 0 ≤ lam - p := by dsimp [lam]; linarith
  have hq_le : 0 ≤ lam - q := by dsimp [lam]; linarith
  have hprod : (lam - p) * (lam - q) = c ^ 2 := by
    calc (lam - p) * (lam - q) = (s ^ 2 - (p - q) ^ 2) / 4 := by dsimp [lam]; ring
      _ = c ^ 2 := by rw [hs_sq]; ring
  have hchar : lam ^ 2 = (p + q) * lam - p * q + |c| ^ 2 := by
    rw [sq_abs]
    calc lam ^ 2 = (p + q) * lam - p * q + (s ^ 2 - (p - q) ^ 2) / 4 := by dsimp [lam]; ring
      _ = (p + q) * lam - p * q + c ^ 2 := by rw [hs_sq]; ring
  refine le_antisymm ?_ ?_
  · let TM := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
    rw [← l2_opNorm_toEuclideanCLM]
    refine TM.opNorm_le_bound hlam_nonneg fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam_nonneg (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    let u₀ : ℝ := ‖x.ofLp 0‖
    let u₁ : ℝ := ‖x.ofLp 1‖
    have hr0 : ‖(TM x).ofLp 0‖ ≤ p * u₀ + |c| * u₁ := by
      have h0 : (TM x).ofLp 0 = (p : ℂ) * x.ofLp 0 + (c : ℂ) * x.ofLp 1 := by
        simp [TM, M, ofLp_toEuclideanCLM, mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0]
      refine (norm_add_le _ _).trans ?_
      simp [u₀, u₁, abs_of_nonneg hp]
    have hr1 : ‖(TM x).ofLp 1‖ ≤ |c| * u₀ + q * u₁ := by
      have h1 : (TM x).ofLp 1 = (c : ℂ) * x.ofLp 0 + (q : ℂ) * x.ofLp 1 := by
        simp [TM, M, ofLp_toEuclideanCLM, mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      simp [u₀, u₁, abs_of_nonneg hq]
    have hsq_le : ‖(TM x).ofLp 0‖ ^ 2 + ‖(TM x).ofLp 1‖ ^ 2 ≤
        (p * u₀ + |c| * u₁) ^ 2 + (|c| * u₀ + q * u₁) ^ 2 :=
      add_le_add
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hr0)
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hr1)
    let α : ℝ := √(lam - p)
    let β : ℝ := √(lam - q)
    have hα : α ^ 2 = lam - p := Real.sq_sqrt hp_le
    have hβ : β ^ 2 = lam - q := Real.sq_sqrt hq_le
    have hαβ : α * β = |c| :=
      (sq_eq_sq₀ (by positivity) (abs_nonneg c)).mp
        (by rw [mul_pow, hα, hβ, sq_abs, hprod])
    have hquad : lam ^ 2 * (u₀ ^ 2 + u₁ ^ 2) -
        ((p * u₀ + |c| * u₁) ^ 2 + (|c| * u₀ + q * u₁) ^ 2) =
        (p + q) * (α * u₀ - β * u₁) ^ 2 := by
      rw [hchar]
      calc ((p + q) * lam - p * q + |c| ^ 2) * (u₀ ^ 2 + u₁ ^ 2) -
            ((p * u₀ + |c| * u₁) ^ 2 + (|c| * u₀ + q * u₁) ^ 2)
          = (p + q) * ((lam - p) * u₀ ^ 2 - 2 * |c| * u₀ * u₁ + (lam - q) * u₁ ^ 2) := by ring
        _ = (p + q) * (α ^ 2 * u₀ ^ 2 - 2 * (α * β) * u₀ * u₁ + β ^ 2 * u₁ ^ 2) := by
          rw [hα, hβ, hαβ]
        _ = (p + q) * (α * u₀ - β * u₁) ^ 2 := by ring
    have hnonneg_quad : 0 ≤ (p + q) * (α * u₀ - β * u₁) ^ 2 := by positivity
    linarith
  · by_cases hc : c = 0
    · have hs0 : s = |p - q| := by
        dsimp [s]
        rw [hc]
        simpa using Real.sqrt_sq_eq_abs (p - q)
      rcases le_total p q with hpq | hqp
      · have hlam_eq : lam = q := by
          dsimp [lam]
          rw [hs0, abs_of_nonpos (sub_nonpos.mpr hpq)]
          ring
        have hq_norm : q ≤ ‖M‖ := by
          simpa [M, abs_of_nonneg hq] using norm_apply_le_l2_opNorm M 1 1
        exact hlam_eq.trans_le hq_norm
      · have hlam_eq : lam = p := by
          dsimp [lam]
          rw [hs0, abs_of_nonneg (sub_nonneg.mpr hqp)]
          ring
        have hp_norm : p ≤ ‖M‖ := by
          simpa [M, abs_of_nonneg hp] using norm_apply_le_l2_opNorm M 0 0
        exact hlam_eq.trans_le hp_norm
    · let TM := toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
      let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(c : ℂ), ((lam - p : ℝ) : ℂ)]
      have hv_ne : v ≠ 0 := by
        intro hv
        apply hc
        have h0 : v.ofLp 0 = 0 := congr_arg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w.ofLp 0) hv
        exact Complex.ofReal_eq_zero.mp (by simpa [v] using h0)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have heig : TM v = (lam : ℂ) • v := by
        change WithLp.toLp 2 (M *ᵥ ![(c : ℂ), ((lam - p : ℝ) : ℂ)]) =
          WithLp.toLp 2 ((lam : ℂ) • ![(c : ℂ), ((lam - p : ℝ) : ℂ)])
        congr 1
        ext i
        fin_cases i
        · rw [mulVec, dotProduct, Fin.sum_univ_two]
          change (p : ℂ) * (c : ℂ) + (c : ℂ) * ((lam - p : ℝ) : ℂ) = (lam : ℂ) * (c : ℂ)
          push_cast
          ring
        · rw [mulVec, dotProduct, Fin.sum_univ_two]
          change (c : ℂ) * (c : ℂ) + (q : ℂ) * ((lam - p : ℝ) : ℂ) =
            (lam : ℂ) * ((lam - p : ℝ) : ℂ)
          have h1 : c * c + q * (lam - p) = lam * (lam - p) := by linarith [hprod, sq c]
          exact_mod_cast h1
      have hmul_le : lam * ‖v‖ ≤ ‖M‖ * ‖v‖ := by
        calc lam * ‖v‖ = ‖(lam : ℂ) • v‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_nonneg]
          _ = ‖TM v‖ := by rw [heig]
          _ ≤ ‖TM‖ * ‖v‖ := TM.le_opNorm v
          _ = ‖M‖ * ‖v‖ := by rw [l2_opNorm_toEuclideanCLM]
      exact le_of_mul_le_mul_right hmul_le hv_pos

/-- Closed-form Euclidean (`ℓ²`) operator norm of a symmetric `2 × 2` matrix with nonnegative
diagonal entries `p, q ≥ 0` and off-diagonal entry `(1 / 2) √d` (`d ≥ 0`). -/
theorem l2_opNorm_fin_two_symm_half_sqrt_of_nonneg {p q d : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    ‖_root_.Matrix.of ![![(p : ℂ), (((1 / 2 : ℝ) * √d : ℝ) : ℂ)],
      ![(((1 / 2 : ℝ) * √d : ℝ) : ℂ), (q : ℂ)]]‖ =
      (p + q + √((p - q) ^ 2 + d)) / 2 := by
  rw [l2_opNorm_fin_two_symm_of_nonneg hp hq ((1 / 2 : ℝ) * √d)]
  have hsq : 4 * ((1 / 2 : ℝ) * √d) ^ 2 = d := by
    calc 4 * ((1 / 2 : ℝ) * √d) ^ 2 = √d ^ 2 := by ring
      _ = d := Real.sq_sqrt hd
  rw [hsq]

/-- Triangle-refinement upper bound: when `0 ≤ d ≤ 4 p q` and `p, q ≥ 0`, the Euclidean operator
norm of `![![p, (1 / 2) √d], ![(1 / 2) √d, q]]` is at most `p + q`. -/
theorem l2_opNorm_fin_two_symm_half_sqrt_le_add {p q d : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd₀ : 0 ≤ d) (hd : d ≤ 4 * p * q) :
    ‖_root_.Matrix.of ![![(p : ℂ), (((1 / 2 : ℝ) * √d : ℝ) : ℂ)],
      ![(((1 / 2 : ℝ) * √d : ℝ) : ℂ), (q : ℂ)]]‖ ≤ p + q := by
  rw [l2_opNorm_fin_two_symm_half_sqrt_of_nonneg hp hq hd₀]
  have hsqrt : √((p - q) ^ 2 + d) ≤ p + q := calc
    √((p - q) ^ 2 + d) ≤ √((p + q) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = p + q := Real.sqrt_sq (add_nonneg hp hq)
  linarith

/-- Equality characterization for `PaperLib.Matrix.l2_opNorm_fin_two_symm_half_sqrt_le_add`: under
`0 ≤ p`, `0 ≤ q`, and `0 ≤ d ≤ 4 p q`, the operator norm equals `p + q` if and only if
`d = 4 p q`. -/
theorem l2_opNorm_fin_two_symm_half_sqrt_eq_add_iff {p q d : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hd₀ : 0 ≤ d) (hd : d ≤ 4 * p * q) :
    ‖_root_.Matrix.of ![![(p : ℂ), (((1 / 2 : ℝ) * √d : ℝ) : ℂ)],
      ![(((1 / 2 : ℝ) * √d : ℝ) : ℂ), (q : ℂ)]]‖ = p + q ↔ d = 4 * p * q := by
  rw [l2_opNorm_fin_two_symm_half_sqrt_of_nonneg hp hq hd₀]
  rcases hd.lt_or_eq with hlt | rfl
  · have hsqrt_lt : √((p - q) ^ 2 + d) < p + q := calc
      √((p - q) ^ 2 + d) < √((p + q) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = p + q := Real.sqrt_sq (add_nonneg hp hq)
    exact ⟨fun heq ↦ by linarith, fun heq ↦ absurd heq hlt.ne⟩
  · have hsqrt_eq : √((p - q) ^ 2 + 4 * p * q) = p + q := by
      rw [show (p - q) ^ 2 + 4 * p * q = (p + q) ^ 2 by ring, Real.sqrt_sq (add_nonneg hp hq)]
    rw [hsqrt_eq]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by ring⟩

end PaperLib.Matrix

namespace PaperLib.CStarAlgebra

open _root_.CStarAlgebra

/-! ### 2. Non-unital C⋆-algebra spectral radius and the sum inequality -/

section NonUnital

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- In a non-unital C⋆-algebra, the complex spectral radius is bounded above by the `nnnorm`. -/
theorem spectralRadius_le_nnNorm (a : B) : spectralRadius ℂ a ≤ ‖a‖₊ := by
  rw [← Unitization.spectralRadius_inr (𝕜 := ℂ) a, ← Unitization.nnNorm_inr (𝕜 := ℂ) a]
  exact _root_.spectralRadius_le_nnNorm (a : Unitization ℂ B)

/-- In a non-unital C⋆-algebra, every element has finite complex spectral radius (`< ⊤`). -/
theorem spectralRadius_lt_top (a : B) : spectralRadius ℂ a < ⊤ :=
  (spectralRadius_le_nnNorm a).trans_lt ENNReal.coe_lt_top

/-- In a non-unital C⋆-algebra, the complex spectral radius is never `⊤`. -/
theorem spectralRadius_ne_top (a : B) : spectralRadius ℂ a ≠ ⊤ :=
  (spectralRadius_lt_top a).ne

/-- Real-valued spectral radius bound `(spectralRadius ℂ a).toReal ≤ ‖a‖` in a non-unital
C⋆-algebra. -/
theorem toReal_spectralRadius_le_norm (a : B) : (spectralRadius ℂ a).toReal ≤ ‖a‖ := by
  simpa only [ENNReal.coe_toReal, coe_nnNorm] using
    ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnNorm a)

end NonUnital

end PaperLib.CStarAlgebra

namespace PaperLib.IsStarNormal

/-- In a non-unital C⋆-algebra, the complex spectral radius of a normal element equals its
`nnnorm`. -/
theorem spectralRadius_eq_nnnorm_of_nonUnital {B : Type*} [NonUnitalCStarAlgebra B]
    (a : B) [_root_.IsStarNormal a] :
    spectralRadius ℂ a = ‖a‖₊ := by
  rw [← Unitization.spectralRadius_inr (𝕜 := ℂ) a, ← Unitization.nnNorm_inr (𝕜 := ℂ) a]
  exact _root_.IsStarNormal.spectralRadius_eq_nnNorm (a : Unitization ℂ B)

/-- In a non-unital C⋆-algebra, the real-valued complex spectral radius of a normal element equals
its norm. -/
theorem toReal_spectralRadius_complex_eq_norm_of_nonUnital {B : Type*} [NonUnitalCStarAlgebra B]
    (a : B) [_root_.IsStarNormal a] :
    (spectralRadius ℂ a).toReal = ‖a‖ := by
  simp [PaperLib.IsStarNormal.spectralRadius_eq_nnnorm_of_nonUnital a]

end PaperLib.IsStarNormal

namespace PaperLib.IsSelfAdjoint

/-- In a non-unital C⋆-algebra, the complex spectral radius of a self-adjoint element equals its
`nnnorm`. -/
theorem spectralRadius_eq_nnnorm_of_nonUnital {B : Type*} [NonUnitalCStarAlgebra B]
    {a : B} (ha : _root_.IsSelfAdjoint a) :
    spectralRadius ℂ a = ‖a‖₊ := by
  rw [← Unitization.spectralRadius_inr (𝕜 := ℂ) a, ← Unitization.nnNorm_inr (𝕜 := ℂ) a]
  exact (ha.inr ℂ).spectralRadius_eq_nnNorm

/-- In a non-unital C⋆-algebra, the real-valued complex spectral radius of a self-adjoint element
equals its norm. -/
theorem toReal_spectralRadius_complex_eq_norm_of_nonUnital {B : Type*} [NonUnitalCStarAlgebra B]
    {a : B} (ha : _root_.IsSelfAdjoint a) :
    (spectralRadius ℂ a).toReal = ‖a‖ := by
  simp [PaperLib.IsSelfAdjoint.spectralRadius_eq_nnnorm_of_nonUnital ha]

end PaperLib.IsSelfAdjoint

namespace PaperLib.CStarAlgebra

open _root_.CStarAlgebra

section UnitalHelper

private lemma spectralRadius_add_le_ofReal_l2_opNorm_fin_two_of_pos
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    (a b : A) {t : ℝ} (ht : 0 < t) (hab : ‖a * b‖ ≤ t ^ 2) :
    spectralRadius ℂ (a + b) ≤
      ENNReal.ofReal ‖_root_.Matrix.of ![![(‖a‖ : ℂ), (t : ℂ)], ![(t : ℂ), (‖b‖ : ℂ)]]‖ := by
  let W : _root_.Matrix (Fin 2) (Fin 2) A :=
    _root_.Matrix.of ![![a, (t⁻¹ : ℂ) • (a * b)], ![(t : ℂ) • (1 : A), b]]
  let N : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![‖a‖, t], ![t, ‖b‖]]
  let Mt : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
    _root_.Matrix.of ![![(‖a‖ : ℂ), (t : ℂ)], ![(t : ℂ), (‖b‖ : ℂ)]]
  have hMt_eq : N.map Complex.ofReal = Mt := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hcol : ∀ k : ℕ,
      (W ^ (k + 1)) 0 0 = a * (a + b) ^ k ∧ (W ^ (k + 1)) 1 0 = (t : ℂ) • (a + b) ^ k := by
    intro k
    induction k with
    | zero => simp [W]
    | succ k ih =>
      rw [pow_succ' W (k + 1)]
      constructor
      · simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, ih.1, ih.2]
        have hW00 : W 0 0 = a := rfl
        have hW01 : W 0 1 = (t⁻¹ : ℂ) • (a * b) := rfl
        rw [hW00, hW01, Algebra.smul_mul_assoc, mul_smul_comm, smul_smul,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne',
          Complex.ofReal_one, one_smul, pow_succ' (a + b) k]
        noncomm_ring
      · simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, ih.1, ih.2]
        have hW10 : W 1 0 = (t : ℂ) • (1 : A) := rfl
        have hW11 : W 1 1 = b := rfl
        rw [hW10, hW11, Algebra.smul_mul_assoc, one_mul, mul_smul_comm, ← smul_add,
          ← add_mul, ← pow_succ' (a + b) k]
  have hN_nonneg : ∀ i j, 0 ≤ N i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [N, ht.le]
  have hWN1 : ∀ i j, ‖W i j‖ ≤ N i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖a‖ ≤ ‖a‖; exact le_rfl
    · change ‖(t⁻¹ : ℂ) • (a * b)‖ ≤ t
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (inv_mul_le_iff₀ ht).mpr (by linarith [sq t])
    · change ‖(t : ℂ) • (1 : A)‖ ≤ t
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_one, mul_one]
    · change ‖b‖ ≤ ‖b‖; exact le_rfl
  have hWN_pow : ∀ m : ℕ, (∀ i j, 0 ≤ (N ^ m) i j) ∧ (∀ i j, ‖(W ^ m) i j‖ ≤ (N ^ m) i j) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp
      · fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ' N m, pow_succ' W m]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [_root_.Matrix.mul_apply]
        exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hN_nonneg i l) (ih.1 l j)
      · rw [_root_.Matrix.mul_apply, _root_.Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        exact (norm_mul_le _ _).trans
          (mul_le_mul (hWN1 i l) (ih.2 l j) (norm_nonneg _) (hN_nonneg i l))
  have ht_le_Mt : t ≤ ‖Mt‖ := by
    simpa [Mt, abs_of_nonneg ht.le] using _root_.Matrix.norm_apply_le_l2_opNorm Mt 1 0
  have hMt_pos : 0 < ‖Mt‖ := ht.trans_le ht_le_Mt
  let C : ℝ := t⁻¹ * ‖Mt‖
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr ht) hMt_pos
  have hpow_bound : ∀ k : ℕ, ‖(a + b) ^ k‖ ≤ C * ‖Mt‖ ^ k := by
    intro k
    have h1 : t * ‖(a + b) ^ k‖ = ‖(W ^ (k + 1)) 1 0‖ := by
      rw [(hcol k).2, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h2 : ‖(W ^ (k + 1)) 1 0‖ ≤ (N ^ (k + 1)) 1 0 := (hWN_pow (k + 1)).2 1 0
    let φ : _root_.Matrix (Fin 2) (Fin 2) ℝ →+* _root_.Matrix (Fin 2) (Fin 2) ℂ :=
      RingHom.mapMatrix Complex.ofRealHom
    have hφN : φ N = Mt := hMt_eq
    have h3 : (N ^ (k + 1)) 1 0 ≤ ‖Mt‖ ^ (k + 1) := by
      have hentry : ((N ^ (k + 1)) 1 0 : ℂ) = (Mt ^ (k + 1)) 1 0 := by
        rw [← hφN, ← map_pow φ N (k + 1)]
        rfl
      calc (N ^ (k + 1)) 1 0
          = ‖((N ^ (k + 1)) 1 0 : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg ((hWN_pow (k + 1)).1 1 0)]
        _ = ‖(Mt ^ (k + 1)) 1 0‖ := by rw [hentry]
        _ ≤ ‖Mt ^ (k + 1)‖ := _root_.Matrix.norm_apply_le_l2_opNorm (Mt ^ (k + 1)) 1 0
        _ ≤ ‖Mt‖ ^ (k + 1) := norm_pow_le' Mt (Nat.succ_pos k)
    have hmul : t * ‖(a + b) ^ k‖ ≤ ‖Mt‖ ^ (k + 1) := by linarith
    calc ‖(a + b) ^ k‖ ≤ t⁻¹ * ‖Mt‖ ^ (k + 1) := (le_inv_mul_iff₀ ht).mpr hmul
      _ = C * ‖Mt‖ ^ k := by dsimp [C]; rw [pow_succ']; ring
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C ^ (1 / (n : ℝ)) * ‖Mt‖)) atTop
        (𝓝 (ENNReal.ofReal ‖Mt‖)) := by
    refine (ENNReal.continuous_ofReal.tendsto ‖Mt‖).comp ?_
    simpa [Real.rpow_zero, one_mul] using
      ((Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
        tendsto_one_div_atTop_nhds_zero_nat).mul_const ‖Mt‖
  have hev_le : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (‖(a + b) ^ n‖ ^ (1 / (n : ℝ))) ≤
        ENNReal.ofReal (C ^ (1 / (n : ℝ)) * ‖Mt‖) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖(a + b) ^ n‖ ^ (1 / (n : ℝ))
        ≤ (C * ‖Mt‖ ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) (hpow_bound n) (by positivity)
      _ = C ^ (1 / (n : ℝ)) * (‖Mt‖ ^ n) ^ (1 / (n : ℝ)) :=
          Real.mul_rpow hC_pos.le (by positivity)
      _ = C ^ (1 / (n : ℝ)) * ‖Mt‖ := by
          rw [← Real.rpow_natCast ‖Mt‖ n, ← Real.rpow_mul hMt_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  exact le_of_tendsto_of_tendsto
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (a + b)) htend_rhs hev_le

end UnitalHelper

section SumInequality

variable {B : Type*} [NonUnitalCStarAlgebra B]

/-- **Abu-Omar–Kittaneh / Zamani spectral radius inequality**: for any elements `a, b` of a
(possibly non-unital) C⋆-algebra `B`, the complex spectral radius of `a + b` is at most the
Euclidean (`ℓ²`) operator norm of `![![‖a‖, √‖a * b‖], ![√‖a * b‖, ‖b‖]]`. -/
theorem spectralRadius_add_le_ofReal_l2_opNorm_fin_two (a b : B) :
    spectralRadius ℂ (a + b) ≤
      ENNReal.ofReal
        ‖_root_.Matrix.of ![![(‖a‖ : ℂ), (√‖a * b‖ : ℂ)], ![(√‖a * b‖ : ℂ), (‖b‖ : ℂ)]]‖ := by
  let A := Unitization ℂ B
  let a' : A := a
  let b' : A := b
  have hspec : spectralRadius ℂ (a + b) = spectralRadius ℂ (a' + b') := by
    rw [← Unitization.spectralRadius_inr (𝕜 := ℂ) (a + b), Unitization.inr_add ℂ a b]
  have hna : ‖a'‖ = ‖a‖ := Unitization.norm_inr a
  have hnb : ‖b'‖ = ‖b‖ := Unitization.norm_inr b
  have hnab : ‖a' * b'‖ = ‖a * b‖ := by
    rw [← Unitization.inr_mul ℂ a b, Unitization.norm_inr]
  rw [hspec,
    PaperLib.Matrix.l2_opNorm_fin_two_symm_of_nonneg (norm_nonneg a) (norm_nonneg b) (√‖a * b‖),
    Real.sq_sqrt (norm_nonneg (a * b))]
  let f : ℝ → ℝ≥0∞ := fun ε ↦
    ENNReal.ofReal ((‖a‖ + ‖b‖ + √((‖a‖ - ‖b‖) ^ 2 + 4 * (‖a * b‖ + ε))) / 2)
  have hf_cont : Continuous f := ENNReal.continuous_ofReal.comp (by fun_prop)
  have htend : Tendsto (fun n : ℕ ↦ f (1 / ((n : ℝ) + 1))) atTop (𝓝 (f 0)) :=
    (hf_cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : ∀ n : ℕ, spectralRadius ℂ (a' + b') ≤ f (1 / ((n : ℝ) + 1)) := by
    intro n
    let tn : ℝ := √(‖a * b‖ + 1 / ((n : ℝ) + 1))
    have htn_pos : 0 < tn := Real.sqrt_pos.mpr (by positivity)
    have htn_sq : tn ^ 2 = ‖a * b‖ + 1 / ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
    have hab_le : ‖a' * b'‖ ≤ tn ^ 2 := by
      rw [hnab, htn_sq]
      exact le_add_of_nonneg_right (by positivity)
    have hstep := spectralRadius_add_le_ofReal_l2_opNorm_fin_two_of_pos a' b' htn_pos hab_le
    rwa [hna, hnb,
      PaperLib.Matrix.l2_opNorm_fin_two_symm_of_nonneg (norm_nonneg a) (norm_nonneg b) tn,
      htn_sq] at hstep
  simpa [f] using ge_of_tendsto' htend hbound

/-- Real-valued **Abu-Omar–Kittaneh / Zamani spectral radius inequality** in a (possibly
non-unital) C⋆-algebra `B`. -/
theorem toReal_spectralRadius_add_le_l2_opNorm_fin_two (a b : B) :
    (spectralRadius ℂ (a + b)).toReal ≤
      ‖_root_.Matrix.of ![![(‖a‖ : ℂ), (√‖a * b‖ : ℂ)], ![(√‖a * b‖ : ℂ), (‖b‖ : ℂ)]]‖ :=
  ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
    (spectralRadius_add_le_ofReal_l2_opNorm_fin_two a b)

/-- Closed-form Euclidean (`ℓ²`) operator norm of the `2 × 2` spectral-radius majorant matrix
`![![‖a‖, √‖a * b‖], ![√‖a * b‖, ‖b‖]]` for `a, b` in a (possibly non-unital) C⋆-algebra `B`. -/
theorem l2_opNorm_spectralRadius_matrix_eq (a b : B) :
    ‖_root_.Matrix.of ![![(‖a‖ : ℂ), (√‖a * b‖ : ℂ)], ![(√‖a * b‖ : ℂ), (‖b‖ : ℂ)]]‖ =
      (‖a‖ + ‖b‖ + √((‖a‖ - ‖b‖) ^ 2 + 4 * ‖a * b‖)) / 2 := by
  rw [PaperLib.Matrix.l2_opNorm_fin_two_symm_of_nonneg (norm_nonneg a) (norm_nonneg b) (√‖a * b‖),
    Real.sq_sqrt (norm_nonneg (a * b))]

/-- Subadditive upper bound `≤ ‖a‖ + ‖b‖` on the Euclidean (`ℓ²`) operator norm of the `2 × 2`
spectral-radius majorant matrix `![![‖a‖, √‖a * b‖], ![√‖a * b‖, ‖b‖]]` in a (possibly non-unital)
C⋆-algebra `B`. -/
theorem l2_opNorm_spectralRadius_matrix_le_add_norm (a b : B) :
    ‖_root_.Matrix.of ![![(‖a‖ : ℂ), (√‖a * b‖ : ℂ)], ![(√‖a * b‖ : ℂ), (‖b‖ : ℂ)]]‖ ≤
      ‖a‖ + ‖b‖ := by
  rw [l2_opNorm_spectralRadius_matrix_eq]
  have hab : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
  have hsq : (‖a‖ - ‖b‖) ^ 2 + 4 * ‖a * b‖ ≤ (‖a‖ + ‖b‖) ^ 2 := by
    linarith [show (‖a‖ + ‖b‖) ^ 2 - (‖a‖ - ‖b‖) ^ 2 = 4 * (‖a‖ * ‖b‖) by ring]
  have hsqrt : √((‖a‖ - ‖b‖) ^ 2 + 4 * ‖a * b‖) ≤ ‖a‖ + ‖b‖ :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)))
  linarith

/-- Closed-form **Abu-Omar–Kittaneh / Zamani spectral radius inequality** in a (possibly
non-unital) C⋆-algebra `B`. -/
theorem toReal_spectralRadius_add_le_half_add_sqrt (a b : B) :
    (spectralRadius ℂ (a + b)).toReal ≤
      (‖a‖ + ‖b‖ + √((‖a‖ - ‖b‖) ^ 2 + 4 * ‖a * b‖)) / 2 :=
  (toReal_spectralRadius_add_le_l2_opNorm_fin_two a b).trans_eq
    (l2_opNorm_spectralRadius_matrix_eq a b)

/-- Symmetrized **Abu-Omar–Kittaneh / Zamani spectral radius inequality** in a (possibly
non-unital) C⋆-algebra `B`, replacing `‖a * b‖` with `min ‖a * b‖ ‖b * a‖` via `a + b = b + a`. -/
theorem toReal_spectralRadius_add_le_symm_min (a b : B) :
    (spectralRadius ℂ (a + b)).toReal ≤
      (‖a‖ + ‖b‖ + √((‖a‖ - ‖b‖) ^ 2 + 4 * min ‖a * b‖ ‖b * a‖)) / 2 := by
  rcases le_total ‖a * b‖ ‖b * a‖ with hab | hba
  · rw [min_eq_left hab]
    exact toReal_spectralRadius_add_le_half_add_sqrt a b
  · rw [min_eq_right hba]
    have h := toReal_spectralRadius_add_le_half_add_sqrt b a
    rwa [add_comm b a, add_comm ‖b‖ ‖a‖, show (‖b‖ - ‖a‖) ^ 2 = (‖a‖ - ‖b‖) ^ 2 by ring] at h

/-- When `a + b` is normal in a (possibly non-unital) C⋆-algebra `B`, the norm `‖a + b‖` itself is
bounded above by the Euclidean (`ℓ²`) operator norm of
`![![‖a‖, √‖a * b‖], ![√‖a * b‖, ‖b‖]]`. -/
theorem norm_add_le_l2_opNorm_fin_two_of_isStarNormal (a b : B) [_root_.IsStarNormal (a + b)] :
    ‖a + b‖ ≤
      ‖_root_.Matrix.of ![![(‖a‖ : ℂ), (√‖a * b‖ : ℂ)], ![(√‖a * b‖ : ℂ), (‖b‖ : ℂ)]]‖ := by
  rw [← PaperLib.IsStarNormal.toReal_spectralRadius_complex_eq_norm_of_nonUnital (a + b)]
  exact toReal_spectralRadius_add_le_l2_opNorm_fin_two a b

end SumInequality

-- Matrix-unit witness in `M₂(ℂ)` with `a = ![![1, 0], ![0, 0]]` and `b = ![![0, 0], ![1, 0]]`
-- demonstrating both strict improvement of the `2 × 2` spectral-radius bound over `‖a + b‖ = √2`
-- and non-commutative asymmetry between `Mab` (`‖Mab‖ = 1`) and `Mba` (`‖Mba‖ = 2`).
example :
    let a : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![(1 : ℂ), 0], ![0, 0]]
    let b : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![(0 : ℂ), 0], ![1, 0]]
    let Mab : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
      _root_.Matrix.of ![![(‖a‖ : ℂ), (√‖a * b‖ : ℂ)], ![(√‖a * b‖ : ℂ), (‖b‖ : ℂ)]]
    let Mba : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
      _root_.Matrix.of ![![(‖b‖ : ℂ), (√‖b * a‖ : ℂ)], ![(√‖b * a‖ : ℂ), (‖a‖ : ℂ)]]
    a * b = 0 ∧ b * a = b ∧ b ≠ 0 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖b * a‖ = 1 ∧
      (spectralRadius ℂ (a + b)).toReal = 1 ∧ ‖Mab‖ = 1 ∧ ‖a + b‖ = √2 ∧
      ‖Mba‖ = 2 ∧ ‖a‖ + ‖b‖ = 2 ∧ ‖Mab‖ < ‖a + b‖ ∧ ‖a + b‖ < ‖Mba‖ := by
  intro a b Mab Mba
  have hab : a * b = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hba : b * a = b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hb_ne : b ≠ 0 := by
    intro h
    have h10 : b 1 0 = 0 := by rw [h]; rfl
    simp [b] at h10
  have ha_norm : ‖a‖ = 1 := by
    have ha_eq : a =
        _root_.Matrix.of ![![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)], ![((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a]
    rw [ha_eq, PaperLib.Matrix.l2_opNorm_fin_two_symm_of_nonneg zero_le_one le_rfl 0]
    norm_num
  have hb_norm : ‖b‖ = 1 := by
    have hstar_b : star b * b = a := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [a, b, _root_.Matrix.star_eq_conjTranspose, _root_.Matrix.conjTranspose_apply,
          _root_.Matrix.mul_apply, Fin.sum_univ_two]
    have hsq : ‖b‖ ^ 2 = 1 ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hstar_b, ha_norm, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg b) zero_le_one).mp hsq
  have hba_norm : ‖b * a‖ = 1 := by rw [hba, hb_norm]
  have hMab : ‖Mab‖ = 1 := by
    dsimp [Mab]
    rw [l2_opNorm_spectralRadius_matrix_eq a b, ha_norm, hb_norm, hab, norm_zero]
    norm_num
  have hab_norm : ‖a + b‖ = √2 := by
    have hstar_ab : star (a + b) * (a + b) = (2 : ℝ) • a := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [a, b, _root_.Matrix.star_eq_conjTranspose, _root_.Matrix.conjTranspose_apply,
          _root_.Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
    have hsq : ‖a + b‖ ^ 2 = (√2) ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hstar_ab, norm_smul, Real.norm_of_nonneg zero_le_two,
        ha_norm, mul_one, Real.sq_sqrt zero_le_two]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq
  have hMba : ‖Mba‖ = 2 := by
    dsimp [Mba]
    rw [l2_opNorm_spectralRadius_matrix_eq b a, hb_norm, ha_norm, hba_norm]
    have h4 : √((1 - 1 : ℝ) ^ 2 + 4 * 1) = 2 := by
      rw [show (1 - 1 : ℝ) ^ 2 + 4 * 1 = 2 ^ 2 by ring, Real.sqrt_sq zero_le_two]
    rw [h4]
    norm_num
  have hadd_norm : ‖a‖ + ‖b‖ = 2 := by rw [ha_norm, hb_norm]; norm_num
  have hr : (spectralRadius ℂ (a + b)).toReal = 1 := by
    refine le_antisymm ((toReal_spectralRadius_add_le_l2_opNorm_fin_two a b).trans_eq hMab) ?_
    have hann : (1 - (a + b)) * (a + b) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a, b, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    have hab_ne : a + b ≠ 0 := by
      intro h0
      have h10 : (a + b) 0 0 = 0 := by rw [h0]; rfl
      simp [a, b] at h10
    have hmem : (1 : ℂ) ∈ spectrum ℂ (a + b) := by
      rw [spectrum.mem_iff, map_one]
      intro hu
      exact hab_ne (hu.mul_right_eq_zero.mp hann)
    have h1_le : (1 : ℝ≥0∞) ≤ spectralRadius ℂ (a + b) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le (1 : ℂ) hmem (by simp)
    simpa using ENNReal.toReal_mono (spectralRadius_ne_top (a + b)) h1_le
  have hMab_lt : ‖Mab‖ < ‖a + b‖ := by
    rw [hMab, hab_norm, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hab_lt_Mba : ‖a + b‖ < ‖Mba‖ := by
    rw [hab_norm, hMba]
    calc √2 < √4 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq zero_le_two]
  exact ⟨hab, hba, hb_ne, ha_norm, hb_norm, hba_norm, hr, hMab, hab_norm, hMba, hadd_norm,
    hMab_lt, hab_lt_Mba⟩

/-- Concrete `2 × 2` matrix benchmark showing that the `2 × 2` operator-norm spectral radius bound
strictly improves the triangle bound `‖A‖ + ‖B‖` on non-commuting matrices `A, B` with
`A * B = 0` and `B * A ≠ 0`. -/
theorem spectralRadius_add_fin_two_strict_lt :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![(1 : ℂ), 0], ![1, 0]]
    let B : _root_.Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![(0 : ℂ), 0], ![1, 1]]
    A * B = 0 ∧ B * A ≠ 0 ∧
      (spectralRadius ℂ (A + B)).toReal ≤
        ‖_root_.Matrix.of ![![(‖A‖ : ℂ), (√‖A * B‖ : ℂ)], ![(√‖A * B‖ : ℂ), (‖B‖ : ℂ)]]‖ ∧
      ‖_root_.Matrix.of ![![(‖A‖ : ℂ), (√‖A * B‖ : ℂ)], ![(√‖A * B‖ : ℂ), (‖B‖ : ℂ)]]‖ <
        ‖A‖ + ‖B‖ := by
  intro A B
  have hAB : A * B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : B * A ≠ 0 := by
    intro h
    have h10 : (B * A) 1 0 = 0 := by rw [h]; rfl
    have h10_val : (B * A) 1 0 = 2 := by
      simp [A, B, _root_.Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    exact two_ne_zero (h10_val.symm.trans h10)
  have hA_pos : 0 < ‖A‖ := lt_of_lt_of_le zero_lt_one (by
    simpa [A] using _root_.Matrix.norm_apply_le_l2_opNorm A 0 0)
  have hB_pos : 0 < ‖B‖ := lt_of_lt_of_le zero_lt_one (by
    simpa [B] using _root_.Matrix.norm_apply_le_l2_opNorm B 1 1)
  refine ⟨hAB, hBA, toReal_spectralRadius_add_le_l2_opNorm_fin_two A B, ?_⟩
  rw [hAB, norm_zero, Real.sqrt_zero,
    PaperLib.Matrix.l2_opNorm_fin_two_symm_of_nonneg (norm_nonneg A) (norm_nonneg B) 0]
  have hsqrt : √((‖A‖ - ‖B‖) ^ 2 + 4 * (0 : ℝ) ^ 2) = |‖A‖ - ‖B‖| := by
    simpa using Real.sqrt_sq_eq_abs (‖A‖ - ‖B‖)
  rw [hsqrt]
  rcases le_total ‖A‖ ‖B‖ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

end PaperLib.CStarAlgebra
