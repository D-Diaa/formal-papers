/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.RotationGroup.ParallelTransport
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Smoothness and Cut-Locus Weighted Lipschitz Regularity of $\mathrm{SO}(3)$ Parallel Transport

This module establishes the analytic regularity of the singularity-free $\mathrm{SO}(3)$ parallel
transport operators defined in
`PaperLib.Geometry.Lie.RotationGroup.ParallelTransport`:

1. **Off-cut-locus real-analyticity and local Lipschitzness**: on the open locus
   $\{ H \in \mathrm{M}_3(\mathbb{R}) \mid -1 < \mathrm{tr}(H) \}$, `Matrix.so3HalfCos`,
   `Matrix.so3HalfSineVec`, and `(H, a) ↦ Matrix.so3PTVec H a` are $C^r$ smooth for every
   regularity order $r : \mathbb{N}\infty\omega$ (hence $C^\infty$ and $C^\omega$), and
   `(H, a) ↦ Matrix.so3PTVec H a` is jointly locally Lipschitz in the Frobenius norm.
2. **Global cut-locus weighted Lipschitz estimate**: when weighted by a radial profile
   `φtilde : ℝ → ℝ` that is $K$-Lipschitz and bounded by $B$ on $[0, \pi]$ with `φtilde π = 0`,
   the weighted transport map `Matrix.so3WeightedPTVec` extends continuously across the cut locus
   $d(R_0, R_1) = \pi$ and satisfies a global explicit Lipschitz inequality both in geodesic
   distance and in ambient Frobenius norm.
3. **Cut-locus sharpness witnesses**: along opposite directions $\pm e_3$ approaching the half-turn
   cut-locus matrix $\mathrm{diag}(-1, -1, 1)$, `Matrix.so3PTVec (·) e₁` converges to $\mp e_2$,
   proving discontinuity of unweighted parallel transport and of `Matrix.so3WeightedPTVec` when
   `φtilde π ≠ 0`.

## Main declarations

* `Matrix.so3WeightedPTVec`, `Matrix.so3WeightedPTVec_def`
* `Matrix.isOpen_trace_gt_neg_one`, `Matrix.contDiffAt_so3HalfCos`,
  `Matrix.contDiffAt_so3HalfSineVec`, `Matrix.contDiffAt_so3PTVec`,
  `Matrix.contDiffOn_so3PTVec`, `Matrix.locallyLipschitzOn_so3PTVec`
* `Matrix.norm_so3WeightedPTVec_sub_le_rotDist`,
  `Matrix.norm_so3WeightedPTVec_sub_le_frobenius`
* `Matrix.not_continuousAt_so3PTVec_cutLocus_witness`,
  `Matrix.not_continuousAt_so3WeightedPTVec_one_witness`
-/

@[expose] public section

open scoped Matrix ContDiff Topology

open PaperLib

namespace Matrix

private lemma mem_specialOrthogonalGroup_transpose' {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Rᵀ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', Matrix.transpose_transpose,
    Matrix.det_transpose]
  exact ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1, (mem_specialOrthogonalGroup_iff.mp hR).2⟩

/-! ### 1. Weighted parallel transport and off-cut-locus smoothness -/

section WeightedAndSmooth

/-- Cut-locus-weighted body-frame parallel transport
$\tilde{\phi}(d(R_0, R_1))\,\mathrm{so3PTVec}(R_0^\top R_1, \mathbf{a})$,
where `R₀` is the source rotation and `R₁` is the target rotation. -/
noncomputable def so3WeightedPTVec (φtilde : ℝ → ℝ) (R₀ R₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  φtilde (rotDist R₀ R₁) • so3PTVec (R₀ᵀ * R₁) a

/-- Definitional equality for `Matrix.so3WeightedPTVec`. -/
theorem so3WeightedPTVec_def (φtilde : ℝ → ℝ) (R₀ R₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (a : Fin 3 → ℝ) :
    so3WeightedPTVec φtilde R₀ R₁ a = φtilde (rotDist R₀ R₁) • so3PTVec (R₀ᵀ * R₁) a := rfl

open scoped Matrix.Norms.Frobenius

/-- The non-cut-locus open set `{H : Matrix (Fin 3) (Fin 3) ℝ | -1 < H.trace}`. -/
theorem isOpen_trace_gt_neg_one : IsOpen {H : Matrix (Fin 3) (Fin 3) ℝ | -1 < H.trace} :=
  isOpen_lt continuous_const continuous_id.matrix_trace

private noncomputable def entryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun A B ↦ by simp
      map_smul' := fun c A ↦ by simp }
    1
    (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private noncomputable def transposeCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun A B ↦ Matrix.transpose_add A B
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }
    1
    (fun M ↦ by
      change ‖Mᵀ‖ ≤ 1 * ‖M‖
      rw [one_mul, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
      refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ))) ?_)
      simpa [transpose_apply, Real.norm_eq_abs, sq_abs, Real.rpow_two] using
        (Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
          (t := (Finset.univ : Finset (Fin 3)))
          (f := fun i j ↦ M j i ^ 2)))

private lemma contDiff_matrixEntry {r : ℕ∞ω} (i j : Fin 3) :
    ContDiff ℝ r (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i j) :=
  (entryCLM i j).contDiff

private lemma contDiff_matrixTrace {r : ℕ∞ω} :
    ContDiff ℝ r (Matrix.trace : Matrix (Fin 3) (Fin 3) ℝ → ℝ) :=
  ContDiff.sum fun i _ ↦ contDiff_matrixEntry i i

private lemma contDiff_skewAxialVec {r : ℕ∞ω} :
    ContDiff ℝ r (Dynamics.skewAxialVec : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → ℝ) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [Dynamics.skewAxialVec_zero] using (contDiff_matrixEntry 1 2).neg
  · simpa [Dynamics.skewAxialVec_one] using contDiff_matrixEntry 0 2
  · simpa [Dynamics.skewAxialVec_two] using (contDiff_matrixEntry 0 1).neg

private lemma contDiff_matrixSubTranspose {r : ℕ∞ω} :
    ContDiff ℝ r (fun H : Matrix (Fin 3) (Fin 3) ℝ ↦ H - Hᵀ) :=
  contDiff_id.sub transposeCLM.contDiff

/-- `Matrix.so3HalfCos` is $C^r$ smooth (including $r = \infty, \omega$) at every matrix with
`-1 < H.trace`. -/
theorem contDiffAt_so3HalfCos {H : Matrix (Fin 3) (Fin 3) ℝ} (htr : -1 < H.trace) (r : ℕ∞ω) :
    ContDiffAt ℝ r so3HalfCos H := by
  have hinner : ContDiffAt ℝ r (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M.trace + 1) / 4) H :=
    ((contDiff_matrixTrace.add contDiff_const).div_const 4).contDiffAt
  exact hinner.sqrt (by linarith)

/-- `Matrix.so3HalfSineVec` is $C^r$ smooth (including $r = \infty, \omega$) at every matrix with
`-1 < H.trace`. -/
theorem contDiffAt_so3HalfSineVec {H : Matrix (Fin 3) (Fin 3) ℝ} (htr : -1 < H.trace) (r : ℕ∞ω) :
    ContDiffAt ℝ r so3HalfSineVec H := by
  have hden : ContDiffAt ℝ r (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ 4 * so3HalfCos M) H :=
    contDiffAt_const.mul (contDiffAt_so3HalfCos htr r)
  have hinv : ContDiffAt ℝ r (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ 1 / (4 * so3HalfCos M)) H :=
    contDiffAt_const.div hden (mul_ne_zero four_ne_zero
      ((so3HalfCos_pos_iff_trace_gt_neg_one H).mpr htr).ne')
  have hvec : ContDiffAt ℝ r
      (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ Dynamics.skewAxialVec (M - Mᵀ)) H :=
    (contDiff_skewAxialVec.comp contDiff_matrixSubTranspose).contDiffAt
  exact hinv.smul hvec

/-- `Matrix.so3PTVec` is jointly $C^r$ smooth (including $r = \infty, \omega$) at every pair
`(H, a)` with `-1 < H.trace`. -/
theorem contDiffAt_so3PTVec {H : Matrix (Fin 3) (Fin 3) ℝ} (htr : -1 < H.trace) (a : Fin 3 → ℝ)
    (r : ℕ∞ω) :
    ContDiffAt ℝ r (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ so3PTVec p.1 p.2) (H, a) := by
  have hfst : ContDiffAt ℝ r
      (Prod.fst : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (H, a) :=
    contDiffAt_fst
  have hc : ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ so3HalfCos p.1) (H, a) :=
    (contDiffAt_so3HalfCos htr r).comp (g := so3HalfCos) (f := Prod.fst) (H, a) hfst
  have hs : ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ so3HalfSineVec p.1) (H, a) :=
    (contDiffAt_so3HalfSineVec htr r).comp (g := so3HalfSineVec) (f := Prod.fst) (H, a) hfst
  have ha : ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ p.2) (H, a) := contDiffAt_snd
  have hs_i : ∀ i : Fin 3, ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ so3HalfSineVec p.1 i) (H, a) :=
    fun i ↦ contDiffAt_pi.mp hs i
  have ha_i : ∀ i : Fin 3, ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ p.2 i) (H, a) :=
    fun i ↦ contDiffAt_pi.mp ha i
  have hdot : ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ so3HalfSineVec p.1 ⬝ᵥ p.2) (H, a) := by
    simp_rw [dotProduct]
    exact ContDiffAt.sum fun i _ ↦ (hs_i i).mul (ha_i i)
  have h1c_ne : 1 + so3HalfCos H ≠ 0 := by linarith [so3HalfCos_nonneg H]
  have hcoeff : ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
        (so3HalfSineVec p.1 ⬝ᵥ p.2) / (1 + so3HalfCos p.1)) (H, a) :=
    hdot.div (contDiffAt_const.add hc) h1c_ne
  have hcross : ContDiffAt ℝ r
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ p.2 ⨯₃ so3HalfSineVec p.1) (H, a) := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    fin_cases i <;> simp_rw [cross_apply]
    · exact ((ha_i 1).mul (hs_i 2)).sub ((ha_i 2).mul (hs_i 1))
    · exact ((ha_i 2).mul (hs_i 0)).sub ((ha_i 0).mul (hs_i 2))
    · exact ((ha_i 0).mul (hs_i 1)).sub ((ha_i 1).mul (hs_i 0))
  exact ((hcoeff.smul hs).add hcross).add (hc.smul ha)

/-- `Matrix.so3PTVec` is jointly $C^r$ smooth on `{p | -1 < p.1.trace}`. -/
theorem contDiffOn_so3PTVec (r : ℕ∞ω) :
    ContDiffOn ℝ r (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ so3PTVec p.1 p.2)
      {p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) | -1 < p.1.trace} := fun p hp ↦
  (contDiffAt_so3PTVec hp p.2 r).contDiffWithinAt

/-- `Matrix.so3PTVec` is jointly locally Lipschitz on `{p | -1 < p.1.trace}` with respect to the
Frobenius norm on `Matrix (Fin 3) (Fin 3) ℝ` and the standard norm on `Fin 3 → ℝ`. -/
theorem locallyLipschitzOn_so3PTVec :
    LocallyLipschitzOn
      {p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) | -1 < p.1.trace}
      (fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ so3PTVec p.1 p.2) := by
  intro p hp
  obtain ⟨K, t, ht, hlip⟩ := (contDiffAt_so3PTVec hp p.2 1).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

end WeightedAndSmooth

/-! ### 2. Global cut-locus Lipschitz bounds -/

section GlobalLipschitz

private noncomputable def vnorm (x : Fin 3 → ℝ) : ℝ := √(x ⬝ᵥ x)

private lemma dotProduct_self_nonneg' (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dotProduct, Fin.sum_univ_three]; simp only [← sq]; positivity

private lemma vnorm_nonneg (x : Fin 3 → ℝ) : 0 ≤ vnorm x := Real.sqrt_nonneg _

private lemma vnorm_zero : vnorm 0 = 0 := by simp [vnorm]

private lemma vnorm_neg (x : Fin 3 → ℝ) : vnorm (-x) = vnorm x := by
  simp [vnorm, neg_dotProduct, dotProduct_neg]

private lemma dotProduct_le_vnorm_mul_vnorm (x y : Fin 3 → ℝ) :
    |x ⬝ᵥ y| ≤ vnorm x * vnorm y := by
  have hsq : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  rw [← abs_of_nonneg (mul_nonneg (vnorm_nonneg x) (vnorm_nonneg y)), ← sq_le_sq]
  simpa [vnorm, mul_pow, Real.sq_sqrt (dotProduct_self_nonneg' x),
    Real.sq_sqrt (dotProduct_self_nonneg' y)] using hsq

private lemma vnorm_add_le (x y : Fin 3 → ℝ) : vnorm (x + y) ≤ vnorm x + vnorm y := by
  refine (sq_le_sq₀ (vnorm_nonneg _) (add_nonneg (vnorm_nonneg x) (vnorm_nonneg y))).mp ?_
  have hca := (abs_le.mp (dotProduct_le_vnorm_mul_vnorm x y)).2
  dsimp [vnorm] at hca ⊢
  rw [Real.sq_sqrt (dotProduct_self_nonneg' (x + y)), add_pow_two,
    Real.sq_sqrt (dotProduct_self_nonneg' x), Real.sq_sqrt (dotProduct_self_nonneg' y),
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]
  linarith

private lemma vnorm_sub_le (x y z : Fin 3 → ℝ) :
    vnorm (x - z) ≤ vnorm (x - y) + vnorm (y - z) := by
  simpa [sub_add_sub_cancel] using vnorm_add_le (x - y) (y - z)

private lemma vnorm_smul (r : ℝ) (x : Fin 3 → ℝ) : vnorm (r • x) = |r| * vnorm x := by
  dsimp [vnorm]
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

private lemma vnorm_cross_le (x y : Fin 3 → ℝ) : vnorm (x ⨯₃ y) ≤ vnorm x * vnorm y := by
  refine (sq_le_sq₀ (vnorm_nonneg _) (mul_nonneg (vnorm_nonneg _) (vnorm_nonneg _))).mp ?_
  dsimp [vnorm]
  rw [Real.sq_sqrt (dotProduct_self_nonneg' (x ⨯₃ y)), mul_pow,
    Real.sq_sqrt (dotProduct_self_nonneg' x), Real.sq_sqrt (dotProduct_self_nonneg' y),
    cross_dot_cross, dotProduct_comm y x]
  nlinarith [sq_nonneg (x ⬝ᵥ y)]

private lemma vnorm_so3PTVec_le {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    vnorm (so3PTVec H a) ≤ vnorm a := by
  rcases eq_or_lt_of_le (neg_one_le_trace_of_mem_specialOrthogonalGroup hH) with htr | htr
  · have hc0 : so3HalfCos H = 0 := by rw [so3HalfCos_def, ← htr]; norm_num
    have hs0 : so3HalfSineVec H = 0 := by simp [so3HalfSineVec_def, hc0]
    simp [so3PTVec_def, hc0, hs0, vnorm_zero, vnorm_nonneg]
  · simp only [vnorm, dotProduct_self_so3PTVec hH htr a, le_refl]

private lemma rotDist_one_transpose_mul {R₀ R₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    rotDist 1 (R₀ᵀ * R₁) = rotDist R₀ R₁ := by
  have h := rotDist_mul_left hR₀.1 (1 : Matrix (Fin 3) (Fin 3) ℝ) (R₀ᵀ * R₁)
  have hRRt : R₀ * R₀ᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR₀.1
  rw [Matrix.mul_one, ← Matrix.mul_assoc, hRRt, Matrix.one_mul] at h
  exact h.symm

private lemma rotDist_transpose_mul_le {R₀ R₁ R₀' R₁' : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₀' : R₀' ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₁' : R₁' ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    rotDist (R₀ᵀ * R₁) (R₀'ᵀ * R₁') ≤ rotDist R₀ R₀' + rotDist R₁ R₁' := by
  have h1 := rotDist_triangle
    (Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose' hR₀) hR₁)
    (Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose' hR₀) hR₁')
    (Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose' hR₀') hR₁')
  rw [rotDist_mul_left (mem_specialOrthogonalGroup_transpose' hR₀).1 R₁ R₁',
    rotDist_mul_right hR₁'.1 R₀ᵀ R₀'ᵀ, rotDist_transpose] at h1
  linarith

private lemma cos_rotDist_eq_quat {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hH₁ : H₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hH₂ : H₂ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (htr₁ : -1 < H₁.trace) (htr₂ : -1 < H₂.trace) :
    Real.cos (rotDist H₁ H₂) =
      2 * (so3HalfCos H₁ * so3HalfCos H₂ + so3HalfSineVec H₁ ⬝ᵥ so3HalfSineVec H₂) ^ 2 - 1 := by
  obtain ⟨hq₁, hr₁⟩ := Quaternion.rotMatrix_so3HalfQuat hH₁ htr₁
  obtain ⟨hq₂, hr₂⟩ := Quaternion.rotMatrix_so3HalfQuat hH₂ htr₂
  set q₁ : Quaternion ℝ := ⟨so3HalfCos H₁, so3HalfSineVec H₁ 0,
    so3HalfSineVec H₁ 1, so3HalfSineVec H₁ 2⟩
  set q₂ : Quaternion ℝ := ⟨so3HalfCos H₂, so3HalfSineVec H₂ 0,
    so3HalfSineVec H₂ 1, so3HalfSineVec H₂ 2⟩
  have htr_q := Quaternion.trace_rotMatrix_transpose_mul_rotMatrix hq₁ hq₂
  rw [hr₁, hr₂] at htr_q
  have hqdot : Quaternion.finFourLinearEquiv.symm q₁ ⬝ᵥ
      Quaternion.finFourLinearEquiv.symm q₂ =
      so3HalfCos H₁ * so3HalfCos H₂ + so3HalfSineVec H₁ ⬝ᵥ so3HalfSineVec H₂ := by
    simp [q₁, q₂, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]; ring
  rw [cos_rotDist hH₁ hH₂, htr_q, hqdot]; ring

private lemma vnorm_so3PTVec_sub_of_quat_nonneg {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hH₁ : H₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hH₂ : H₂ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (htr₁ : -1 < H₁.trace) (htr₂ : -1 < H₂.trace)
    (hdot : 0 ≤ so3HalfCos H₁ * so3HalfCos H₂ + so3HalfSineVec H₁ ⬝ᵥ so3HalfSineVec H₂)
    (a : Fin 3 → ℝ) :
    vnorm (so3PTVec H₁ a - so3PTVec H₂ a) ≤ (5 / 2 : ℝ) * rotDist H₁ H₂ * vnorm a := by
  set c₁ := so3HalfCos H₁; set c₂ := so3HalfCos H₂
  set s₁ := so3HalfSineVec H₁; set s₂ := so3HalfSineVec H₂
  have hc₁0 : 0 ≤ c₁ := so3HalfCos_nonneg H₁
  have hc₂0 : 0 ≤ c₂ := so3HalfCos_nonneg H₂
  have hs₁_le : vnorm s₁ ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (so3HalfSineVec_dotProduct_self_le_one hH₁)
  have hs₂_le : vnorm s₂ ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (so3HalfSineVec_dotProduct_self_le_one hH₂)
  have hcos_half_sq : Real.cos (rotDist H₁ H₂ / 2) ^ 2 = (c₁ * c₂ + s₁ ⬝ᵥ s₂) ^ 2 := by
    rw [Real.cos_sq, mul_div_cancel₀ _ two_ne_zero, cos_rotDist_eq_quat hH₁ hH₂ htr₁ htr₂]; ring
  have hcos_half_nn : 0 ≤ Real.cos (rotDist H₁ H₂ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [rotDist_nonneg H₁ H₂, Real.pi_pos],
      by linarith [rotDist_le_pi H₁ H₂]⟩
  have hcos_half : Real.cos (rotDist H₁ H₂ / 2) = c₁ * c₂ + s₁ ⬝ᵥ s₂ :=
    (sq_eq_sq₀ hcos_half_nn hdot).mp hcos_half_sq
  have hdiff_sq : (c₁ - c₂) ^ 2 + (s₁ - s₂) ⬝ᵥ (s₁ - s₂) ≤ (rotDist H₁ H₂) ^ 2 / 4 := by
    have h1 := so3HalfCos_sq_add_so3HalfSineVec_dotProduct hH₁ htr₁
    have h2 := so3HalfCos_sq_add_so3HalfSineVec_dotProduct hH₂ htr₂
    have hexp : (c₁ - c₂) ^ 2 + (s₁ - s₂) ⬝ᵥ (s₁ - s₂) = 2 - 2 * (c₁ * c₂ + s₁ ⬝ᵥ s₂) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm s₂ s₁]
      change (c₁ - c₂) ^ 2 + (s₁ ⬝ᵥ s₁ - s₁ ⬝ᵥ s₂ - (s₁ ⬝ᵥ s₂ - s₂ ⬝ᵥ s₂)) = _
      linarith [h1, h2]
    have hsin4 : 2 - 2 * (c₁ * c₂ + s₁ ⬝ᵥ s₂) = 4 * Real.sin (rotDist H₁ H₂ / 4) ^ 2 := by
      rw [← hcos_half, Real.sin_sq_eq_half_sub,
        show 2 * (rotDist H₁ H₂ / 4) = rotDist H₁ H₂ / 2 by ring]
      ring
    have hsin_le : Real.sin (rotDist H₁ H₂ / 4) ≤ rotDist H₁ H₂ / 4 :=
      Real.sin_le (by linarith [rotDist_nonneg H₁ H₂])
    have hsin_nn : 0 ≤ Real.sin (rotDist H₁ H₂ / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [rotDist_nonneg H₁ H₂])
        (by linarith [rotDist_le_pi H₁ H₂, Real.pi_pos])
    rw [hexp, hsin4]
    nlinarith [sq_le_sq₀ hsin_nn (by linarith [rotDist_nonneg H₁ H₂])]
  have hc_diff : |c₁ - c₂| ≤ rotDist H₁ H₂ / 2 := by
    have hss := dotProduct_self_nonneg' (s₁ - s₂)
    have hsq : |c₁ - c₂| ^ 2 ≤ (rotDist H₁ H₂ / 2) ^ 2 := by rw [sq_abs]; linarith
    exact (sq_le_sq₀ (abs_nonneg _) (by linarith [rotDist_nonneg H₁ H₂])).mp hsq
  have hs_diff : vnorm (s₁ - s₂) ≤ rotDist H₁ H₂ / 2 := by
    have hsq : vnorm (s₁ - s₂) ^ 2 ≤ (rotDist H₁ H₂ / 2) ^ 2 := by
      dsimp [vnorm]; rw [Real.sq_sqrt (dotProduct_self_nonneg' _)]; linarith [sq_nonneg (c₁ - c₂)]
    exact (sq_le_sq₀ (vnorm_nonneg _) (by linarith [rotDist_nonneg H₁ H₂])).mp hsq
  have h1c₁ : 1 ≤ 1 + c₁ := by linarith
  have h1c₂ : 1 ≤ 1 + c₂ := by linarith
  have hden₁ : 1 + c₁ ≠ 0 := by linarith
  have hden₂ : 1 + c₂ ≠ 0 := by linarith
  have hsplit : so3PTVec H₁ a - so3PTVec H₂ a =
      (((s₁ - s₂) ⬝ᵥ a) / (1 + c₁)) • s₁ + ((s₂ ⬝ᵥ a) / (1 + c₁)) • (s₁ - s₂) +
      ((s₂ ⬝ᵥ a) * (1 / (1 + c₁) - 1 / (1 + c₂))) • s₂ +
      (a ⨯₃ (s₁ - s₂)) + (c₁ - c₂) • a := by
    have hcross : a ⨯₃ (s₁ - s₂) = a ⨯₃ s₁ - a ⨯₃ s₂ := map_sub (crossProduct a) s₁ s₂
    rw [so3PTVec_def, so3PTVec_def, hcross, sub_dotProduct]
    have hinv : (s₂ ⬝ᵥ a) * (1 / (1 + c₁) - 1 / (1 + c₂)) =
        (s₂ ⬝ᵥ a) / (1 + c₁) - (s₂ ⬝ᵥ a) / (1 + c₂) := by ring
    rw [hinv]
    dsimp [c₁, c₂, s₁, s₂]
    simp only [sub_smul, smul_sub, sub_div]
    module
  have hinv_diff : |1 / (1 + c₁) - 1 / (1 + c₂)| ≤ |c₁ - c₂| := by
    have hsub : 1 / (1 + c₁) - 1 / (1 + c₂) = (c₂ - c₁) / ((1 + c₁) * (1 + c₂)) := by
      field_simp [hden₁, hden₂]; ring
    rw [hsub, abs_div, abs_sub_comm]
    have hprod : 1 ≤ |(1 + c₁) * (1 + c₂)| := by
      rw [abs_of_pos (mul_pos (by linarith) (by linarith))]; nlinarith
    exact div_le_self (abs_nonneg _) hprod
  have ht1 : vnorm ((((s₁ - s₂) ⬝ᵥ a) / (1 + c₁)) • s₁) ≤ vnorm (s₁ - s₂) * vnorm a := by
    rw [vnorm_smul, abs_div, abs_of_pos (by linarith : 0 < 1 + c₁)]
    have hb1 : |(s₁ - s₂) ⬝ᵥ a| / (1 + c₁) ≤ |(s₁ - s₂) ⬝ᵥ a| := div_le_self (abs_nonneg _) h1c₁
    calc
      |(s₁ - s₂) ⬝ᵥ a| / (1 + c₁) * vnorm s₁ ≤ |(s₁ - s₂) ⬝ᵥ a| * 1 :=
          mul_le_mul hb1 hs₁_le (vnorm_nonneg _) (abs_nonneg _)
      _ = |(s₁ - s₂) ⬝ᵥ a| := mul_one _
      _ ≤ vnorm (s₁ - s₂) * vnorm a := dotProduct_le_vnorm_mul_vnorm _ _
  have ht2 : vnorm (((s₂ ⬝ᵥ a) / (1 + c₁)) • (s₁ - s₂)) ≤ vnorm (s₁ - s₂) * vnorm a := by
    rw [vnorm_smul, abs_div, abs_of_pos (by linarith : 0 < 1 + c₁)]
    have hdot2 : |s₂ ⬝ᵥ a| ≤ vnorm a := by
      simpa [one_mul] using (dotProduct_le_vnorm_mul_vnorm s₂ a).trans
        (mul_le_mul_of_nonneg_right hs₂_le (vnorm_nonneg a))
    have hb2 : |s₂ ⬝ᵥ a| / (1 + c₁) ≤ vnorm a := (div_le_self (abs_nonneg _) h1c₁).trans hdot2
    rw [mul_comm (vnorm (s₁ - s₂)) (vnorm a)]
    exact mul_le_mul_of_nonneg_right hb2 (vnorm_nonneg _)
  have ht3 : vnorm (((s₂ ⬝ᵥ a) * (1 / (1 + c₁) - 1 / (1 + c₂))) • s₂) ≤ |c₁ - c₂| * vnorm a := by
    rw [vnorm_smul, abs_mul]
    have hdot2 : |s₂ ⬝ᵥ a| ≤ vnorm a := by
      simpa [one_mul] using (dotProduct_le_vnorm_mul_vnorm s₂ a).trans
        (mul_le_mul_of_nonneg_right hs₂_le (vnorm_nonneg a))
    have hb3 : |s₂ ⬝ᵥ a| * |1 / (1 + c₁) - 1 / (1 + c₂)| ≤ vnorm a * |c₁ - c₂| :=
      mul_le_mul hdot2 hinv_diff (abs_nonneg _) (vnorm_nonneg a)
    rw [mul_comm |c₁ - c₂| (vnorm a)]
    exact (mul_le_mul hb3 hs₂_le (vnorm_nonneg _)
      (mul_nonneg (vnorm_nonneg a) (abs_nonneg _))).trans_eq (mul_one _)
  have ht4 : vnorm (a ⨯₃ (s₁ - s₂)) ≤ vnorm (s₁ - s₂) * vnorm a := by
    rw [mul_comm]; exact vnorm_cross_le a (s₁ - s₂)
  have ht5 : vnorm ((c₁ - c₂) • a) ≤ |c₁ - c₂| * vnorm a := (vnorm_smul _ _).le
  rw [hsplit]
  have hsum := (vnorm_add_le _ _).trans
    (add_le_add ((vnorm_add_le _ _).trans (add_le_add ((vnorm_add_le _ _).trans
      (add_le_add ((vnorm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)) ht5)
  linarith [mul_le_mul_of_nonneg_right hs_diff (vnorm_nonneg a),
    mul_le_mul_of_nonneg_right hc_diff (vnorm_nonneg a)]

private lemma pi_sub_rotDist_le_so3HalfCos {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Real.pi - rotDist 1 H ≤ Real.pi * so3HalfCos H := by
  set α := (Real.pi - rotDist 1 H) / 2
  have hα_nn : 0 ≤ α := by dsimp [α]; linarith [rotDist_le_pi 1 H]
  have hα_le : α ≤ Real.pi / 2 := by dsimp [α]; linarith [rotDist_nonneg 1 H]
  have hjordan : (2 / Real.pi) * α ≤ Real.sin α := Real.mul_le_sin hα_nn hα_le
  have hsin_eq : Real.sin α = so3HalfCos H := by
    rw [so3HalfCos_eq_cos_half hH, ← Real.cos_pi_div_two_sub]
    congr 1; dsimp [α]; ring
  rw [hsin_eq] at hjordan
  have hmul : Real.pi * ((2 / Real.pi) * α) ≤ Real.pi * so3HalfCos H :=
    mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
  have hcancel : Real.pi * ((2 / Real.pi) * α) = Real.pi - rotDist 1 H := by
    dsimp [α]; field_simp [Real.pi_ne_zero]
  linarith

private lemma vnorm_so3WeightedPTVec_sub_one_cutLocus {φtilde : ℝ → ℝ} {K B : ℝ}
    (hK0 : 0 ≤ K) (hB0 : 0 ≤ B)
    (hφ_lip : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      |φtilde x - φtilde y| ≤ K * |x - y|)
    (hφ_pi : φtilde Real.pi = 0)
    {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hH₁ : H₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hH₂ : H₂ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (htr₁ : H₁.trace = -1) (a₁ : Fin 3 → ℝ) :
    vnorm (φtilde (rotDist 1 H₁) • so3PTVec H₁ a₁ - φtilde (rotDist 1 H₂) • so3PTVec H₂ a₁) ≤
      ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * rotDist H₁ H₂ * vnorm a₁ := by
  set θ₁ := rotDist 1 H₁; set θ₂ := rotDist 1 H₂
  have hθ₁_eq : θ₁ = Real.pi := by
    dsimp [θ₁]; rw [rotDist_def, Matrix.transpose_one, Matrix.one_mul, htr₁]; norm_num
  have hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨rotDist_nonneg _ _, rotDist_le_pi _ _⟩
  have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hθ_diff : |θ₁ - θ₂| ≤ rotDist H₁ H₂ := by
    have h1 := rotDist_triangle (one_mem _) hH₂ hH₁
    have h2 := rotDist_triangle (one_mem _) hH₁ hH₂
    rw [rotDist_comm H₂ H₁] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hφ₁ : φtilde θ₁ = 0 := by rw [hθ₁_eq, hφ_pi]
  rw [hφ₁, zero_smul, zero_sub, vnorm_neg, vnorm_smul]
  have hbd2 : |φtilde θ₂| ≤ K * rotDist H₁ H₂ := by
    have h := hφ_lip θ₂ hθ₂ Real.pi hpi_mem
    rw [hφ_pi, sub_zero, ← hθ₁_eq, abs_sub_comm θ₂ θ₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hθ_diff hK0)
  have hle_const : K ≤ (Real.pi / 2) * K + (5 / 2 : ℝ) * B := by
    nlinarith [Real.two_le_pi]
  calc
    |φtilde θ₂| * vnorm (so3PTVec H₂ a₁) ≤ (K * rotDist H₁ H₂) * vnorm a₁ :=
        mul_le_mul hbd2 (vnorm_so3PTVec_le hH₂ a₁) (vnorm_nonneg _)
          (mul_nonneg hK0 (rotDist_nonneg _ _))
    _ ≤ ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * rotDist H₁ H₂ * vnorm a₁ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle_const (rotDist_nonneg _ _)) (vnorm_nonneg a₁)

private lemma vnorm_so3WeightedPTVec_sub_one_le {φtilde : ℝ → ℝ} {K B : ℝ} (hK0 : 0 ≤ K)
    (hB0 : 0 ≤ B)
    (hφ_lip : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      |φtilde x - φtilde y| ≤ K * |x - y|)
    (hφ_pi : φtilde Real.pi = 0) (hφ_bd : ∀ r ∈ Set.Icc (0 : ℝ) Real.pi, |φtilde r| ≤ B)
    {H₁ H₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hH₁ : H₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hH₂ : H₂ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (a₁ a₂ : Fin 3 → ℝ) :
    vnorm (φtilde (rotDist 1 H₁) • so3PTVec H₁ a₁ - φtilde (rotDist 1 H₂) • so3PTVec H₂ a₂) ≤
      ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * rotDist H₁ H₂ * vnorm a₁ +
        B * vnorm (a₁ - a₂) := by
  set θ₁ := rotDist 1 H₁; set θ₂ := rotDist 1 H₂
  have hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨rotDist_nonneg _ _, rotDist_le_pi _ _⟩
  have hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨rotDist_nonneg _ _, rotDist_le_pi _ _⟩
  have hpi_mem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hθ_diff : |θ₁ - θ₂| ≤ rotDist H₁ H₂ := by
    have h1 := rotDist_triangle (one_mem _) hH₂ hH₁
    have h2 := rotDist_triangle (one_mem _) hH₁ hH₂
    rw [rotDist_comm H₂ H₁] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hB₂ : |φtilde θ₂| ≤ B := hφ_bd θ₂ hθ₂
  have ha_step : vnorm (φtilde θ₂ • so3PTVec H₂ a₁ - φtilde θ₂ • so3PTVec H₂ a₂) ≤
      B * vnorm (a₁ - a₂) := by
    rw [← smul_sub, ← so3PTVec_sub, vnorm_smul]
    exact mul_le_mul hB₂ (vnorm_so3PTVec_le hH₂ (a₁ - a₂)) (vnorm_nonneg _) hB0
  have htri := vnorm_sub_le
    (φtilde θ₁ • so3PTVec H₁ a₁) (φtilde θ₂ • so3PTVec H₂ a₁) (φtilde θ₂ • so3PTVec H₂ a₂)
  refine htri.trans (add_le_add ?_ ha_step)
  rcases eq_or_lt_of_le (neg_one_le_trace_of_mem_specialOrthogonalGroup hH₁) with htr₁ | htr₁
  · exact vnorm_so3WeightedPTVec_sub_one_cutLocus hK0 hB0 hφ_lip hφ_pi hH₁ hH₂ htr₁.symm a₁
  · rcases eq_or_lt_of_le (neg_one_le_trace_of_mem_specialOrthogonalGroup hH₂) with htr₂ | htr₂
    · have hswap := vnorm_so3WeightedPTVec_sub_one_cutLocus hK0 hB0 hφ_lip hφ_pi hH₂ hH₁
        htr₂.symm a₁
      rw [← neg_sub (φtilde θ₁ • _), vnorm_neg, rotDist_comm H₂ H₁] at hswap
      exact hswap
    · set c₁ := so3HalfCos H₁; set c₂ := so3HalfCos H₂
      set s₁ := so3HalfSineVec H₁; set s₂ := so3HalfSineVec H₂
      by_cases hdot : 0 ≤ c₁ * c₂ + s₁ ⬝ᵥ s₂
      · have hsplit := vnorm_sub_le (φtilde θ₁ • so3PTVec H₁ a₁) (φtilde θ₂ • so3PTVec H₁ a₁)
          (φtilde θ₂ • so3PTVec H₂ a₁)
        have ha : vnorm (φtilde θ₁ • so3PTVec H₁ a₁ - φtilde θ₂ • so3PTVec H₁ a₁) ≤
            K * rotDist H₁ H₂ * vnorm a₁ := by
          rw [← sub_smul, vnorm_smul]
          have hlip := (hφ_lip θ₁ hθ₁ θ₂ hθ₂).trans (mul_le_mul_of_nonneg_left hθ_diff hK0)
          exact mul_le_mul hlip (vnorm_so3PTVec_le hH₁ a₁) (vnorm_nonneg _)
            (mul_nonneg hK0 (rotDist_nonneg _ _))
        have hb : vnorm (φtilde θ₂ • so3PTVec H₁ a₁ - φtilde θ₂ • so3PTVec H₂ a₁) ≤
            ((5 / 2 : ℝ) * B) * rotDist H₁ H₂ * vnorm a₁ := by
          rw [← smul_sub, vnorm_smul]
          have hpt := vnorm_so3PTVec_sub_of_quat_nonneg hH₁ hH₂ htr₁ htr₂ hdot a₁
          calc
            |φtilde θ₂| * vnorm (so3PTVec H₁ a₁ - so3PTVec H₂ a₁)
                ≤ B * ((5 / 2 : ℝ) * rotDist H₁ H₂ * vnorm a₁) :=
                mul_le_mul hB₂ hpt (vnorm_nonneg _) hB0
            _ = (5 / 2 : ℝ) * B * rotDist H₁ H₂ * vnorm a₁ := by ring
        have hconst : K + (5 / 2 : ℝ) * B ≤ (Real.pi / 2) * K + (5 / 2 : ℝ) * B := by
          nlinarith [Real.two_le_pi]
        calc
          vnorm (φtilde θ₁ • so3PTVec H₁ a₁ - φtilde θ₂ • so3PTVec H₂ a₁)
              ≤ K * rotDist H₁ H₂ * vnorm a₁ + (5 / 2 : ℝ) * B * rotDist H₁ H₂ * vnorm a₁ :=
              hsplit.trans (add_le_add ha hb)
          _ = (K + (5 / 2 : ℝ) * B) * rotDist H₁ H₂ * vnorm a₁ := by ring
          _ ≤ ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * rotDist H₁ H₂ * vnorm a₁ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hconst (rotDist_nonneg _ _)) (vnorm_nonneg a₁)
      · push Not at hdot
        have hcos_half_sq : Real.cos (rotDist H₁ H₂ / 2) ^ 2 = (-(c₁ * c₂ + s₁ ⬝ᵥ s₂)) ^ 2 := by
          rw [Real.cos_sq, mul_div_cancel₀ _ two_ne_zero,
            cos_rotDist_eq_quat hH₁ hH₂ htr₁ htr₂]; ring
        have hcos_half_nn : 0 ≤ Real.cos (rotDist H₁ H₂ / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [rotDist_nonneg H₁ H₂, Real.pi_pos],
            by linarith [rotDist_le_pi H₁ H₂]⟩
        have hcos_half : Real.cos (rotDist H₁ H₂ / 2) = -(c₁ * c₂ + s₁ ⬝ᵥ s₂) :=
          (sq_eq_sq₀ hcos_half_nn (by linarith)).mp hcos_half_sq
        have hc_sum_sq : (c₁ + c₂) ^ 2 ≤ (rotDist H₁ H₂) ^ 2 / 4 := by
          have h1 := so3HalfCos_sq_add_so3HalfSineVec_dotProduct hH₁ htr₁
          have h2 := so3HalfCos_sq_add_so3HalfSineVec_dotProduct hH₂ htr₂
          have hss := dotProduct_self_nonneg' (s₁ + s₂)
          have hexp : (c₁ + c₂) ^ 2 + (s₁ + s₂) ⬝ᵥ (s₁ + s₂) =
              2 + 2 * (c₁ * c₂ + s₁ ⬝ᵥ s₂) := by
            rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm s₂ s₁]
            change (c₁ + c₂) ^ 2 + (s₁ ⬝ᵥ s₁ + s₁ ⬝ᵥ s₂ + (s₁ ⬝ᵥ s₂ + s₂ ⬝ᵥ s₂)) = _
            linarith [h1, h2]
          have hsin4 : 2 + 2 * (c₁ * c₂ + s₁ ⬝ᵥ s₂) = 4 * Real.sin (rotDist H₁ H₂ / 4) ^ 2 := by
            rw [← neg_neg (c₁ * c₂ + s₁ ⬝ᵥ s₂), ← hcos_half, Real.sin_sq_eq_half_sub,
              show 2 * (rotDist H₁ H₂ / 4) = rotDist H₁ H₂ / 2 by ring]
            ring
          have hsin_le : Real.sin (rotDist H₁ H₂ / 4) ≤ rotDist H₁ H₂ / 4 :=
            Real.sin_le (by linarith [rotDist_nonneg H₁ H₂])
          have hsin_nn : 0 ≤ Real.sin (rotDist H₁ H₂ / 4) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [rotDist_nonneg H₁ H₂])
              (by linarith [rotDist_le_pi H₁ H₂, Real.pi_pos])
          nlinarith [sq_le_sq₀ hsin_nn (by linarith [rotDist_nonneg H₁ H₂])]
        have hc_sum : c₁ + c₂ ≤ rotDist H₁ H₂ / 2 :=
          (sq_le_sq₀ (add_nonneg (so3HalfCos_nonneg _) (so3HalfCos_nonneg _))
            (by linarith [rotDist_nonneg H₁ H₂])).mp (by rw [div_pow]; linarith)
        have hpi_sum : (Real.pi - θ₁) + (Real.pi - θ₂) ≤ (Real.pi / 2) * rotDist H₁ H₂ := by
          have hp1 := pi_sub_rotDist_le_so3HalfCos hH₁
          have hp2 := pi_sub_rotDist_le_so3HalfCos hH₂
          nlinarith [Real.pi_pos]
        have hbd1 : |φtilde θ₁| ≤ K * (Real.pi - θ₁) := by
          have := hφ_lip θ₁ hθ₁ Real.pi hpi_mem
          rwa [hφ_pi, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ₁.2)] at this
        have hbd2 : |φtilde θ₂| ≤ K * (Real.pi - θ₂) := by
          have := hφ_lip θ₂ hθ₂ Real.pi hpi_mem
          rwa [hφ_pi, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ₂.2)] at this
        have hsum_v : vnorm (φtilde θ₁ • so3PTVec H₁ a₁ - φtilde θ₂ • so3PTVec H₂ a₁) ≤
            ((Real.pi / 2) * K) * rotDist H₁ H₂ * vnorm a₁ := by
          have ht : vnorm (φtilde θ₁ • so3PTVec H₁ a₁ - φtilde θ₂ • so3PTVec H₂ a₁) ≤
              vnorm (φtilde θ₁ • so3PTVec H₁ a₁) + vnorm (φtilde θ₂ • so3PTVec H₂ a₁) := by
            rw [sub_eq_add_neg]
            simpa only [vnorm_neg] using
              vnorm_add_le (φtilde θ₁ • so3PTVec H₁ a₁) (-(φtilde θ₂ • so3PTVec H₂ a₁))
          rw [vnorm_smul, vnorm_smul] at ht
          have h1' : |φtilde θ₁| * vnorm (so3PTVec H₁ a₁) ≤ K * (Real.pi - θ₁) * vnorm a₁ :=
            mul_le_mul hbd1 (vnorm_so3PTVec_le hH₁ a₁) (vnorm_nonneg _)
              (mul_nonneg hK0 (sub_nonneg.mpr hθ₁.2))
          have h2' : |φtilde θ₂| * vnorm (so3PTVec H₂ a₁) ≤ K * (Real.pi - θ₂) * vnorm a₁ :=
            mul_le_mul hbd2 (vnorm_so3PTVec_le hH₂ a₁) (vnorm_nonneg _)
              (mul_nonneg hK0 (sub_nonneg.mpr hθ₂.2))
          calc
            vnorm (φtilde θ₁ • so3PTVec H₁ a₁ - φtilde θ₂ • so3PTVec H₂ a₁)
                ≤ K * ((Real.pi - θ₁) + (Real.pi - θ₂)) * vnorm a₁ := by linarith
            _ ≤ K * ((Real.pi / 2) * rotDist H₁ H₂) * vnorm a₁ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_sum hK0)
                  (vnorm_nonneg a₁)
            _ = (Real.pi / 2) * K * rotDist H₁ H₂ * vnorm a₁ := by ring
        exact hsum_v.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (rotDist_nonneg _ _)) (vnorm_nonneg a₁))

/-- **Global geodesic-distance Lipschitz bound across the cut locus**: if $\tilde{\phi}$ is
$K$-Lipschitz and bounded by $B$ on $[0, \pi]$ with $\tilde{\phi}(\pi) = 0$, then for all
$R_0, R_1, R_0', R_1' \in \mathrm{SO}(3)$ and $\mathbf{a}_1, \mathbf{a}_2 \in \mathbb{R}^3$,
\[
  \|\mathrm{so3WeightedPTVec}(\tilde{\phi}, R_0, R_1, \mathbf{a}_1) -
    \mathrm{so3WeightedPTVec}(\tilde{\phi}, R_0', R_1', \mathbf{a}_2)\|_2
  \le \left(\frac{\pi}{2} K + \frac{5}{2} B\right)
      \bigl(d(R_0, R_0') + d(R_1, R_1')\bigr)\|\mathbf{a}_1\|_2
    + B \|\mathbf{a}_1 - \mathbf{a}_2\|_2.
\] -/
theorem norm_so3WeightedPTVec_sub_le_rotDist {φtilde : ℝ → ℝ} {K B : ℝ}
    (hK0 : 0 ≤ K) (hB0 : 0 ≤ B)
    (hφ_lip : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      |φtilde x - φtilde y| ≤ K * |x - y|)
    (hφ_pi : φtilde Real.pi = 0) (hφ_bd : ∀ r ∈ Set.Icc (0 : ℝ) Real.pi, |φtilde r| ≤ B)
    {R₀ R₁ R₀' R₁' : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₀' : R₀' ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₁' : R₁' ∈ specialOrthogonalGroup (Fin 3) ℝ) (a₁ a₂ : Fin 3 → ℝ) :
    √((so3WeightedPTVec φtilde R₀ R₁ a₁ - so3WeightedPTVec φtilde R₀' R₁' a₂) ⬝ᵥ
        (so3WeightedPTVec φtilde R₀ R₁ a₁ - so3WeightedPTVec φtilde R₀' R₁' a₂)) ≤
      ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * (rotDist R₀ R₀' + rotDist R₁ R₁') * √(a₁ ⬝ᵥ a₁) +
        B * √((a₁ - a₂) ⬝ᵥ (a₁ - a₂)) := by
  have hH₁ := Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose' hR₀) hR₁
  have hH₂ := Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose' hR₀') hR₁'
  have hd := rotDist_transpose_mul_le hR₀ hR₁ hR₀' hR₁'
  have hbound := vnorm_so3WeightedPTVec_sub_one_le hK0 hB0 hφ_lip hφ_pi hφ_bd hH₁ hH₂ a₁ a₂
  rw [rotDist_one_transpose_mul hR₀, rotDist_one_transpose_mul hR₀'] at hbound
  change vnorm (so3WeightedPTVec φtilde R₀ R₁ a₁ - so3WeightedPTVec φtilde R₀' R₁' a₂) ≤
    ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * (rotDist R₀ R₀' + rotDist R₁ R₁') * vnorm a₁ +
      B * vnorm (a₁ - a₂)
  refine hbound.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity)) (vnorm_nonneg a₁)

section FrobeniusBound

open scoped Matrix.Norms.Frobenius

private lemma norm_le_vnorm (x : Fin 3 → ℝ) : ‖x‖ ≤ vnorm x := by
  refine (pi_norm_le_iff_of_nonneg (vnorm_nonneg x)).mpr fun i ↦ ?_
  have hsq : x i ^ 2 ≤ x ⬝ᵥ x := by
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma vnorm_le_sqrt_three_mul_norm (x : Fin 3 → ℝ) : vnorm x ≤ Real.sqrt 3 * ‖x‖ := by
  have hsq : x ⬝ᵥ x ≤ 3 * ‖x‖ ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    have h0 : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0) 2
    have h1 : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1) 2
    have h2 : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 2) 2
    simp only [← sq]
    linarith
  change √(x ⬝ᵥ x) ≤ _
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg x)), mul_pow,
    Real.sq_sqrt (by norm_num)]
  exact Real.sqrt_le_sqrt hsq

/-- **Global Frobenius/sup-norm Lipschitz bound across the cut locus**: under the hypotheses of
`Matrix.norm_so3WeightedPTVec_sub_le_rotDist`, the difference norm on `Fin 3 → ℝ` is bounded
linearly in the Frobenius displacements `‖R₀ - R₀'‖ + ‖R₁ - R₁'‖` and `‖a₁ - a₂‖`. -/
theorem norm_so3WeightedPTVec_sub_le_frobenius {φtilde : ℝ → ℝ} {K B : ℝ}
    (hK0 : 0 ≤ K) (hB0 : 0 ≤ B)
    (hφ_lip : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ∀ y ∈ Set.Icc (0 : ℝ) Real.pi,
      |φtilde x - φtilde y| ≤ K * |x - y|)
    (hφ_pi : φtilde Real.pi = 0) (hφ_bd : ∀ r ∈ Set.Icc (0 : ℝ) Real.pi, |φtilde r| ≤ B)
    {R₀ R₁ R₀' R₁' : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₀' : R₀' ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₁' : R₁' ∈ specialOrthogonalGroup (Fin 3) ℝ) (a₁ a₂ : Fin 3 → ℝ) :
    ‖so3WeightedPTVec φtilde R₀ R₁ a₁ - so3WeightedPTVec φtilde R₀' R₁' a₂‖ ≤
      ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * (Real.pi / (2 * Real.sqrt 2)) *
          (‖R₀ - R₀'‖ + ‖R₁ - R₁'‖) * √(a₁ ⬝ᵥ a₁) +
        B * Real.sqrt 3 * ‖a₁ - a₂‖ := by
  have hd₀ := rotDist_le_pi_div_two_sqrt_two_mul_norm hR₀ hR₀'
  have hd₁ := rotDist_le_pi_div_two_sqrt_two_mul_norm hR₁ hR₁'
  have hmain := norm_so3WeightedPTVec_sub_le_rotDist hK0 hB0 hφ_lip hφ_pi hφ_bd
    hR₀ hR₁ hR₀' hR₁' a₁ a₂
  have h1 : ‖so3WeightedPTVec φtilde R₀ R₁ a₁ - so3WeightedPTVec φtilde R₀' R₁' a₂‖ ≤
      vnorm (so3WeightedPTVec φtilde R₀ R₁ a₁ - so3WeightedPTVec φtilde R₀' R₁' a₂) :=
    norm_le_vnorm _
  have h2 : rotDist R₀ R₀' + rotDist R₁ R₁' ≤
      (Real.pi / (2 * Real.sqrt 2)) * (‖R₀ - R₀'‖ + ‖R₁ - R₁'‖) := by linarith
  have h3 : B * √((a₁ - a₂) ⬝ᵥ (a₁ - a₂)) ≤ B * Real.sqrt 3 * ‖a₁ - a₂‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (vnorm_le_sqrt_three_mul_norm (a₁ - a₂)) hB0
  calc
    ‖so3WeightedPTVec φtilde R₀ R₁ a₁ - so3WeightedPTVec φtilde R₀' R₁' a₂‖
        ≤ ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * (rotDist R₀ R₀' + rotDist R₁ R₁') *
            √(a₁ ⬝ᵥ a₁) + B * √((a₁ - a₂) ⬝ᵥ (a₁ - a₂)) := h1.trans hmain
    _ ≤ ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) *
          ((Real.pi / (2 * Real.sqrt 2)) * (‖R₀ - R₀'‖ + ‖R₁ - R₁'‖)) * √(a₁ ⬝ᵥ a₁) +
          B * Real.sqrt 3 * ‖a₁ - a₂‖ := by
        refine add_le_add ?_ h3
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by positivity)) (vnorm_nonneg a₁)
    _ = ((Real.pi / 2) * K + (5 / 2 : ℝ) * B) * (Real.pi / (2 * Real.sqrt 2)) *
          (‖R₀ - R₀'‖ + ‖R₁ - R₁'‖) * √(a₁ ⬝ᵥ a₁) +
          B * Real.sqrt 3 * ‖a₁ - a₂‖ := by ring

end FrobeniusBound

end GlobalLipschitz

/-! ### 3. Cut-locus discontinuity sharpness witnesses -/

section SharpnessWitnesses

open scoped Matrix.Norms.Frobenius

/-- **Cut-locus discontinuity witness**: approaching the cut-locus matrix
`H* = diag(-1, -1, 1) = exp(π E₃)` from `H₊(ε) = exp((π - ε) E₃)` vs
`H₋(ε) = exp((π - ε)(-E₃))` yields `so3PTVec (H₊ ε) e₁ → -e₂` while
`so3PTVec (H₋ ε) e₁ → +e₂`, so `so3PTVec` has no continuous limit at `H*`. -/
theorem not_continuousAt_so3PTVec_cutLocus_witness :
    let Hstar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]
    let e₁ : Fin 3 → ℝ := Pi.single 0 1
    let e₂ : Fin 3 → ℝ := Pi.single 1 1
    let e₃ : Fin 3 → ℝ := Pi.single 2 1
    Hstar ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      Hstar.trace = -1 ∧
      (∀ ε : ℝ, 0 < ε → ε < Real.pi →
        so3PTVec (NormedSpace.exp ((Real.pi - ε) • TauCeti.crossProductMatrix ℝ e₃)) e₁ =
          Real.cos ((Real.pi - ε) / 2) • e₁ - Real.sin ((Real.pi - ε) / 2) • e₂ ∧
        so3PTVec (NormedSpace.exp ((Real.pi - ε) • TauCeti.crossProductMatrix ℝ (-e₃))) e₁ =
          Real.cos ((Real.pi - ε) / 2) • e₁ + Real.sin ((Real.pi - ε) / 2) • e₂) ∧
      ¬ ContinuousAt (fun H : Matrix (Fin 3) (Fin 3) ℝ ↦ so3PTVec H e₁) Hstar := by
  intro Hstar e₁ e₂ e₃
  have he₃ : e₃ ⬝ᵥ e₃ = 1 := by simp [e₃]
  have hne₃ : (-e₃) ⬝ᵥ (-e₃) = 1 := by simp [e₃]
  have he₁₃ : e₃ ⬝ᵥ e₁ = 0 := by simp [e₁, e₃]
  have hcross13 : e₁ ⨯₃ e₃ = -e₂ := by
    ext i; fin_cases i <;> simp [e₁, e₂, e₃]
  have hcross13_neg : e₁ ⨯₃ (-e₃) = e₂ := by
    ext i; fin_cases i <;> simp [e₁, e₂, e₃]
  have hHstar_eq : Hstar = NormedSpace.exp (Real.pi • TauCeti.crossProductMatrix ℝ e₃) := by
    rw [exp_pi_smul_crossProductMatrix he₃]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [Hstar, e₃, Matrix.vecMulVec_apply]); norm_num
  have hHstar_mem : Hstar ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [hHstar_eq]; exact exp_smul_crossProductMatrix_mem_specialOrthogonalGroup Real.pi e₃
  have hHstar_tr : Hstar.trace = -1 := by
    simp [Hstar, Matrix.trace, Fin.sum_univ_three]
  have heval : ∀ ε : ℝ, 0 < ε → ε < Real.pi →
      so3PTVec (NormedSpace.exp ((Real.pi - ε) • TauCeti.crossProductMatrix ℝ e₃)) e₁ =
        Real.cos ((Real.pi - ε) / 2) • e₁ - Real.sin ((Real.pi - ε) / 2) • e₂ ∧
      so3PTVec (NormedSpace.exp ((Real.pi - ε) • TauCeti.crossProductMatrix ℝ (-e₃))) e₁ =
        Real.cos ((Real.pi - ε) / 2) • e₁ + Real.sin ((Real.pi - ε) / 2) • e₂ := by
    intro ε h0 hpi
    have h1 := so3PTVec_eq_rodrigues (θ := Real.pi - ε) he₃ (by linarith) (by linarith) rfl e₁
    have h2 := so3PTVec_eq_rodrigues (θ := Real.pi - ε) hne₃ (by linarith) (by linarith) rfl e₁
    rw [he₁₃, mul_zero, zero_smul, zero_add, add_comm, hcross13, smul_neg, ← sub_eq_add_neg] at h1
    rw [neg_dotProduct, he₁₃, neg_zero, mul_zero, zero_smul, zero_add, hcross13_neg, add_comm]
      at h2
    exact ⟨h1, h2⟩
  refine ⟨hHstar_mem, hHstar_tr, heval, fun hcont ↦ ?_⟩
  let gp : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦
    NormedSpace.exp ((Real.pi - ε) • TauCeti.crossProductMatrix ℝ e₃)
  let gm : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦
    NormedSpace.exp ((Real.pi - ε) • TauCeti.crossProductMatrix ℝ (-e₃))
  have hcont_exp : ∀ v : Fin 3 → ℝ, Continuous
      (fun ε : ℝ ↦ NormedSpace.exp ((Real.pi - ε) • TauCeti.crossProductMatrix ℝ v)) := fun v ↦
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hlim_gp : Filter.Tendsto gp (nhds 0) (nhds Hstar) := by
    have hev0 : gp 0 = Hstar := by dsimp [gp]; rw [sub_zero, ← hHstar_eq]
    rw [← hev0]; exact (hcont_exp e₃).continuousAt (x := (0 : ℝ))
  have hlim_gm : Filter.Tendsto gm (nhds 0) (nhds Hstar) := by
    have hev0 : gm 0 = Hstar := by
      dsimp [gm]; rw [sub_zero, map_neg, smul_neg, ← neg_smul,
        ← exp_pi_smul_eq_exp_neg_pi_smul he₃, ← hHstar_eq]
    rw [← hev0]; exact (hcont_exp (-e₃)).continuousAt (x := (0 : ℝ))
  have h1 : Filter.Tendsto (fun ε : ℝ ↦ so3PTVec (gp ε) e₁) (nhds 0)
      (nhds (so3PTVec Hstar e₁)) := hcont.tendsto.comp hlim_gp
  have h2 : Filter.Tendsto (fun ε : ℝ ↦ so3PTVec (gm ε) e₁) (nhds 0)
      (nhds (so3PTVec Hstar e₁)) := hcont.tendsto.comp hlim_gm
  have hlim_r1 : Filter.Tendsto
      (fun ε : ℝ ↦ Real.cos ((Real.pi - ε) / 2) • e₁ - Real.sin ((Real.pi - ε) / 2) • e₂)
      (nhds 0) (nhds (-e₂)) := by
    have hc : Continuous (fun ε : ℝ ↦
        Real.cos ((Real.pi - ε) / 2) • e₁ - Real.sin ((Real.pi - ε) / 2) • e₂) :=
      ((Real.continuous_cos.comp ((continuous_const.sub continuous_id).div_const 2)).smul
        continuous_const).sub
        ((Real.continuous_sin.comp ((continuous_const.sub continuous_id).div_const 2)).smul
          continuous_const)
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hlim_r2 : Filter.Tendsto
      (fun ε : ℝ ↦ Real.cos ((Real.pi - ε) / 2) • e₁ + Real.sin ((Real.pi - ε) / 2) • e₂)
      (nhds 0) (nhds e₂) := by
    have hc : Continuous (fun ε : ℝ ↦
        Real.cos ((Real.pi - ε) / 2) • e₁ + Real.sin ((Real.pi - ε) / 2) • e₂) :=
      ((Real.continuous_cos.comp ((continuous_const.sub continuous_id).div_const 2)).smul
        continuous_const).add
        ((Real.continuous_sin.comp ((continuous_const.sub continuous_id).div_const 2)).smul
          continuous_const)
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hev_eq1 : (fun ε : ℝ ↦ so3PTVec (gp ε) e₁) =ᶠ[nhdsWithin 0 (Set.Ioo 0 Real.pi)]
      fun ε : ℝ ↦ Real.cos ((Real.pi - ε) / 2) • e₁ - Real.sin ((Real.pi - ε) / 2) • e₂ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (heval ε hε.1 hε.2).1
  have hev_eq2 : (fun ε : ℝ ↦ so3PTVec (gm ε) e₁) =ᶠ[nhdsWithin 0 (Set.Ioo 0 Real.pi)]
      fun ε : ℝ ↦ Real.cos ((Real.pi - ε) / 2) • e₁ + Real.sin ((Real.pi - ε) / 2) • e₂ :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (heval ε hε.1 hε.2).2
  have hnebot : (nhdsWithin (0 : ℝ) (Set.Ioo 0 Real.pi)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (closure_Ioo Real.pi_ne_zero.symm ▸ ⟨le_rfl, Real.pi_pos.le⟩)
  have hval1 : so3PTVec Hstar e₁ = -e₂ :=
    tendsto_nhds_unique (h1.mono_left nhdsWithin_le_nhds)
      ((hlim_r1.mono_left nhdsWithin_le_nhds).congr' hev_eq1.symm)
  have hval2 : so3PTVec Hstar e₁ = e₂ :=
    tendsto_nhds_unique (h2.mono_left nhdsWithin_le_nhds)
      ((hlim_r2.mono_left nhdsWithin_le_nhds).congr' hev_eq2.symm)
  have heq_e2 : -e₂ 1 = e₂ 1 := congrFun (hval1.symm.trans hval2) 1
  simp only [e₂, Pi.single_eq_same] at heq_e2
  norm_num at heq_e2

/-- **Cut-locus weight sharpness witness**: for constant weight `φtilde ≡ 1` (violating
`φtilde π = 0`), `Matrix.so3WeightedPTVec (fun _ ↦ 1) 1 · e₁` fails continuity at
`diag(-1, -1, 1)`. -/
theorem not_continuousAt_so3WeightedPTVec_one_witness :
    let Hstar : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -1, 1]
    let e₁ : Fin 3 → ℝ := Pi.single 0 1
    ¬ ContinuousAt (fun R : Matrix (Fin 3) (Fin 3) ℝ ↦
      so3WeightedPTVec (fun _ ↦ (1 : ℝ)) 1 R e₁) Hstar := by
  intro Hstar e₁ hcont
  have hdisc := not_continuousAt_so3PTVec_cutLocus_witness.2.2.2
  refine hdisc (hcont.congr ?_)
  exact Filter.Eventually.of_forall fun R ↦ by
    simp [so3WeightedPTVec_def, Matrix.transpose_one, e₁]

end SharpnessWitnesses

end Matrix
