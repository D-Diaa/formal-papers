/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.InducedLpNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Basic

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normal

/-!
# Bauer–Fike Perturbation, Brauer Ovals, Ostrowski Discs, and Hoffman–Wielandt Bridge

This module establishes foundational matrix eigenvalue perturbation and localization theory in
numerical linear algebra, building on the canonical induced $\ell^p$ matrix operator norm
`Matrix.lpOpNorm` from `PaperLib.LinearAlgebra.Matrix.InducedLpNorm`:

1. **Induced $\ell^p$ operator norm extensions**: exact diagonal-matrix evaluation
   `Matrix.lpOpNorm p (diagonal d) = ‖d‖` for every `1 ≤ p ≤ ∞` over `[RCLike 𝕜]`, and agreement
   `Matrix.lpOpNorm 2 A = ‖A‖` with the Euclidean `ℓ²` operator norm over `[RCLike 𝕜]`.
2. **Bauer–Fike eigenvalue perturbation theorem**:
   - `bauer_fike_diagonalizable`: for any diagonalizable matrix `A = V * diagonal d * V⁻¹` over
     `[RCLike 𝕜]` and any `1 ≤ p ≤ ∞`, every `μ ∈ spectrum 𝕜 (A + E)` lies within
     `Matrix.lpOpNorm p V * Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E` of some
     `λ ∈ spectrum 𝕜 A`.
   - `bauer_fike_normal_l2`: unitary-diagonalization specialization for normal complex matrices
     `[IsStarNormal A]` with `κ₂(V) = 1`, giving `∃ λ ∈ spectrum ℂ A, ‖μ - λ‖ ≤ ‖E‖` and the
     metric-distance form `Metric.infDist μ (spectrum ℂ A) ≤ ‖E‖`.
   - `bauer_fike_single_eigenvector_condition`: Wilkinson's first-order eigenvalue condition number
     `1 / ‖⟪y, x⟫_𝕜‖` for normalized right and left eigenvectors `(x, y)` with `⟪y, x⟫_𝕜 ≠ 0`,
     together with exact derivative evaluation `μ' = ⟪y, E x⟫_𝕜 / ⟪y, x⟫_𝕜` and a
     finite-perturbation Rayleigh-quotient error identity.
3. **Brauer's ovals of Cassini and Ostrowski's convex discs**:
   - `brauerOval`, `spectrum_subset_iUnion_brauerOval`, strict refinement of Gershgorin row discs,
     and `levy_desplanques_brauer_isUnit` (doubly diagonally dominant invertibility).
   - `ostrowskiDisc`, `spectrum_subset_iUnion_ostrowskiDisc`, endpoint identification with row
     (`α = 1`) and column (`α = 0`) Gershgorin discs, and Ostrowski invertibility.
4. **Hoffman–Wielandt Hermitian matrix bridge**:
   - `hoffman_wielandt_matrix_bridge` and `hoffman_wielandt_matrix_perm`: optimal-matching `ℓ²`
     eigenvalue perturbation bound `∑ k, (λ_k(A) - λ_k(B)) ^ 2 ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2`
     for Hermitian matrices over `[RCLike 𝕜]`, bridging
     `TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Basic`.

## Main declarations

- `NumericalAnalysis.EigenPerturbation.lpOpNorm_diagonal`,
  `NumericalAnalysis.EigenPerturbation.lpOpNorm_two_eq_l2_opNorm`.
- `NumericalAnalysis.EigenPerturbation.bauer_fike_diagonalizable`,
  `NumericalAnalysis.EigenPerturbation.bauer_fike_normal_l2`,
  `NumericalAnalysis.EigenPerturbation.infDist_spectrum_le_l2_opNorm_of_isStarNormal`,
  `NumericalAnalysis.EigenPerturbation.eigConditionNumber`,
  `NumericalAnalysis.EigenPerturbation.bauer_fike_single_eigenvector_condition`.
- `NumericalAnalysis.EigenPerturbation.brauerOval`,
  `NumericalAnalysis.EigenPerturbation.spectrum_subset_iUnion_brauerOval`,
  `NumericalAnalysis.EigenPerturbation.levy_desplanques_brauer_isUnit`.
- `NumericalAnalysis.EigenPerturbation.ostrowskiDisc`,
  `NumericalAnalysis.EigenPerturbation.spectrum_subset_iUnion_ostrowskiDisc`,
  `NumericalAnalysis.EigenPerturbation.ostrowski_isUnit`.
- `NumericalAnalysis.EigenPerturbation.hoffman_wielandt_matrix_bridge`,
  `NumericalAnalysis.EigenPerturbation.hoffman_wielandt_matrix_perm`.
-/

public section

open Filter Matrix
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Topology

namespace NumericalAnalysis.EigenPerturbation

/-! ### Induced $\ell^p$ Matrix Operator Norm Extensions ($1 \le p \le \infty$) -/

section LpOperatorNorm

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma piLp_norm_diagonal_mul_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : n → 𝕜)
    (x : PiLp p (fun _ : n ↦ 𝕜)) :
    ‖Matrix.toPiLpCLM p (diagonal d) x‖ ≤ ‖d‖ * ‖x‖ := by
  by_cases hp : p = ∞
  · subst hp
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ ?_)
      (mul_nonneg (norm_nonneg d) (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    simp only [Matrix.toPiLpCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, norm_mul]
    exact mul_le_mul (norm_le_pi_norm d i)
      (le_ciSup (f := fun j ↦ ‖x j‖) (Set.finite_range _).bddAbove i)
      (norm_nonneg _) (norm_nonneg d)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))) hp
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    have hsum :
        ∑ i : n, ‖(Matrix.toPiLpCLM p (diagonal d) x) i‖ ^ p.toReal ≤
          ‖d‖ ^ p.toReal * ∑ i : n, ‖x i‖ ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Matrix.toPiLpCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, norm_mul]
      rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm d i) hp_pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      (∑ i : n, ‖(Matrix.toPiLpCLM p (diagonal d) x) i‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (‖d‖ ^ p.toReal * ∑ i : n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hsum (by positivity)
      _ = (‖d‖ ^ p.toReal) ^ (1 / p.toReal) *
            (∑ i : n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg d) _)
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖d‖ * (∑ i : n, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul (norm_nonneg d), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Exact evaluation of the induced `ℓ^p` operator norm `Matrix.lpOpNorm` on diagonal matrices:
`Matrix.lpOpNorm p (diagonal d) = ‖d‖` (the sup norm `max_i ‖d i‖`) for every `1 ≤ p ≤ ∞`. -/
@[simp, grind =]
theorem lpOpNorm_diagonal (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : n → 𝕜) :
    Matrix.lpOpNorm p (diagonal d) = ‖d‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.lpOpNorm_def]
    exact (Matrix.toPiLpCLM p (diagonal d)).opNorm_le_bound (norm_nonneg d)
      (piLp_norm_diagonal_mul_le p d)
  · rw [pi_norm_le_iff_of_nonneg (Matrix.lpOpNorm_nonneg p _)]
    intro i
    let e : PiLp p (fun _ : n ↦ 𝕜) := WithLp.toLp p (Pi.single i (1 : 𝕜))
    have he_norm : ‖e‖ = 1 := by
      by_cases hp : p = ∞
      · subst hp
        rw [PiLp.norm_eq_ciSup]
        refine le_antisymm (Real.iSup_le (fun j ↦ ?_) zero_le_one) ?_
        · by_cases hji : j = i <;> simp [e, hji]
        · simpa [e] using le_ciSup (f := fun j ↦ ‖e j‖) (Set.finite_range _).bddAbove i
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))) hp
        rw [PiLp.norm_eq_sum hp_pos]
        have hsum : ∑ j : n, ‖e j‖ ^ p.toReal = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [e]
          · intro j _ hji
            simp [e, hji, Real.zero_rpow hp_pos.ne']
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum, Real.one_rpow]
    have hact : Matrix.toPiLpCLM p (diagonal d) e = (d i) • e := by
      ext j
      by_cases hji : j = i <;> simp [e, hji]
    have hle : ‖Matrix.toPiLpCLM p (diagonal d) e‖ ≤ Matrix.lpOpNorm p (diagonal d) * ‖e‖ := by
      rw [Matrix.lpOpNorm_def]
      exact (Matrix.toPiLpCLM p (diagonal d)).le_opNorm e
    rwa [hact, norm_smul, he_norm, mul_one, mul_one] at hle

/-- At `p = 2`, `Matrix.lpOpNorm 2 A` coincides with the `Matrix.Norms.L2Operator` norm `‖A‖`
over any `[RCLike 𝕜]`. -/
@[simp, grind =]
theorem lpOpNorm_two_eq_l2_opNorm (A : Matrix n n 𝕜) :
    Matrix.lpOpNorm 2 A = ‖A‖ := by
  rw [Matrix.lpOpNorm_def, Matrix.cstar_norm_def]
  congr 1

end LpOperatorNorm

/-! ### Bauer–Fike Eigenvalue Perturbation Theorem and Wilkinson Condition Number -/

section BauerFike

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma exists_eigenvector_of_mem_spectrum {A : Matrix n n 𝕜} {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 A) : ∃ x : n → 𝕜, x ≠ 0 ∧ A *ᵥ x = μ • x := by
  have hnotunit : ¬ IsUnit (μ • (1 : Matrix n n 𝕜) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hμ
  have hdet : (μ • (1 : Matrix n n 𝕜) - A).det = 0 := by
    by_contra hne
    exact hnotunit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨x, hx0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨x, hx0, ?_⟩
  have hsub : μ • x - A *ᵥ x = 0 := by
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hker
  exact (sub_eq_zero.mp hsub).symm

private lemma diagonal_mem_spectrum_of_similar {A V : Matrix n n 𝕜} {d : n → 𝕜}
    (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) (i : n) :
    d i ∈ spectrum 𝕜 A := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  have hmul : d i • (1 : Matrix n n 𝕜) - A =
      V * (d i • (1 : Matrix n n 𝕜) - diagonal d) * V⁻¹ := by
    rw [hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det V |>.mp hV)]
  have hdet : (d i • (1 : Matrix n n 𝕜) - A).det = 0 := by
    rw [hmul, Matrix.det_mul, Matrix.det_mul]
    have hdiag : (d i • (1 : Matrix n n 𝕜) - diagonal d).det = 0 := by
      have heq : d i • (1 : Matrix n n 𝕜) - diagonal d = diagonal (fun j ↦ d i - d j) := by
        ext r c
        by_cases hrc : r = c <;> simp [hrc]
      rw [heq, Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (d i))
    simp [hdiag]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu) hdet

/-- **Bauer–Fike eigenvalue perturbation theorem in every induced $\ell^p$ norm**
($1 \le p \le \infty$): if `A = V * diagonal d * V⁻¹` with `IsUnit V`, then for any perturbation `E`
and any `μ ∈ spectrum 𝕜 (A + E)`, there exists `λ ∈ spectrum 𝕜 A` such that
`‖μ - λ‖ ≤ Matrix.lpOpNorm p V * Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E`. -/
theorem bauer_fike_diagonalizable (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A V E : Matrix n n 𝕜} {d : n → 𝕜} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹)
    {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 (A + E)) :
    ∃ lam ∈ spectrum 𝕜 A,
      ‖μ - lam‖ ≤ Matrix.lpOpNorm p V * Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E := by
  by_cases hmem : μ ∈ Set.range d
  · obtain ⟨i, rfl⟩ := hmem
    refine ⟨d i, diagonal_mem_spectrum_of_similar hV hA i, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (Matrix.lpOpNorm_nonneg p V) (Matrix.lpOpNorm_nonneg p V⁻¹))
      (Matrix.lpOpNorm_nonneg p E)
  · obtain ⟨x, hx0, hEx⟩ := exists_eigenvector_of_mem_spectrum hμ
    have hne_d : ∀ i : n, μ - d i ≠ 0 := fun i h ↦ hmem ⟨i, (sub_eq_zero.mp h).symm⟩
    have hnonempty : Nonempty n := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact hx0 (Subsingleton.elim x 0)
    have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    have hVVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdetV
    have hVinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdetV
    let Dinv : Matrix n n 𝕜 := diagonal (fun i ↦ (μ - d i)⁻¹)
    have hDmul : Dinv * (μ • (1 : Matrix n n 𝕜) - diagonal d) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Dinv, inv_mul_cancel₀ (hne_d i)]
      · simp [Dinv, hij]
    have hfixed : (V * Dinv * V⁻¹ * E) *ᵥ x = x := by
      have hAE : (μ • (1 : Matrix n n 𝕜) - A) *ᵥ x = E *ᵥ x := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hadd : A *ᵥ x + E *ᵥ x = μ • x := by
          simpa [Matrix.add_mulVec] using hEx
        exact sub_eq_of_eq_add' hadd.symm
      have hfactor : μ • (1 : Matrix n n 𝕜) - A =
          V * (μ • (1 : Matrix n n 𝕜) - diagonal d) * V⁻¹ := by
        rw [hA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hVVinv]
      calc
        (V * Dinv * V⁻¹ * E) *ᵥ x
            = (V * Dinv * V⁻¹) *ᵥ (E *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = (V * Dinv * V⁻¹) *ᵥ ((V * (μ • 1 - diagonal d) * V⁻¹) *ᵥ x) := by
          rw [← hfactor, hAE]
        _ = (V * Dinv * V⁻¹ * (V * (μ • 1 - diagonal d) * V⁻¹)) *ᵥ x := by
          rw [Matrix.mulVec_mulVec]
        _ = (V * (Dinv * (V⁻¹ * V) * (μ • 1 - diagonal d)) * V⁻¹) *ᵥ x := by
          simp only [Matrix.mul_assoc]
        _ = (1 : Matrix n n 𝕜) *ᵥ x := by
          rw [hVinvV, Matrix.mul_one, hDmul, Matrix.mul_one, hVVinv]
        _ = x := Matrix.one_mulVec x
    let xp : PiLp p (fun _ : n ↦ 𝕜) := WithLp.toLp p x
    have hxp_pos : 0 < ‖xp‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hx0 (congrArg WithLp.ofLp h0)
    have hnorm_le :
        ‖xp‖ ≤ Matrix.lpOpNorm p V * Matrix.lpOpNorm p Dinv *
          Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E * ‖xp‖ := by
      have h1 : Matrix.toPiLpCLM p (V * Dinv * V⁻¹ * E) xp = xp := by
        rw [Matrix.toPiLpCLM_apply, WithLp.ofLp_toLp, hfixed]
      calc
        ‖xp‖ = ‖Matrix.toPiLpCLM p (V * Dinv * V⁻¹ * E) xp‖ := by rw [h1]
        _ ≤ Matrix.lpOpNorm p (V * Dinv * V⁻¹ * E) * ‖xp‖ := by
          rw [Matrix.lpOpNorm_def]
          exact (Matrix.toPiLpCLM p (V * Dinv * V⁻¹ * E)).le_opNorm xp
        _ ≤ (Matrix.lpOpNorm p V * Matrix.lpOpNorm p Dinv *
              Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E) * ‖xp‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hxp_pos.le
          have h12 := Matrix.lpOpNorm_mul_le p (V * Dinv * V⁻¹) E
          have h23 := Matrix.lpOpNorm_mul_le p (V * Dinv) V⁻¹
          have h34 := Matrix.lpOpNorm_mul_le p V Dinv
          calc
            Matrix.lpOpNorm p (V * Dinv * V⁻¹ * E)
                ≤ Matrix.lpOpNorm p (V * Dinv * V⁻¹) * Matrix.lpOpNorm p E := h12
            _ ≤ (Matrix.lpOpNorm p (V * Dinv) * Matrix.lpOpNorm p V⁻¹) * Matrix.lpOpNorm p E :=
              mul_le_mul_of_nonneg_right h23 (Matrix.lpOpNorm_nonneg p E)
            _ ≤ (Matrix.lpOpNorm p V * Matrix.lpOpNorm p Dinv * Matrix.lpOpNorm p V⁻¹) *
                  Matrix.lpOpNorm p E :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h34 (Matrix.lpOpNorm_nonneg p V⁻¹))
                (Matrix.lpOpNorm_nonneg p E)
    have hone_le :
        1 ≤ Matrix.lpOpNorm p V * Matrix.lpOpNorm p Dinv *
          Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E := by
      nlinarith
    have hDinv_eq : Matrix.lpOpNorm p Dinv = ‖fun i : n ↦ (μ - d i)⁻¹‖ := lpOpNorm_diagonal p _
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : n ↦ ‖(μ - d i)⁻¹‖)
      Finset.univ_nonempty
    have hDinv_le : Matrix.lpOpNorm p Dinv ≤ ‖(μ - d i₀)⁻¹‖ := by
      rw [hDinv_eq, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun j ↦ hi₀ j (Finset.mem_univ j)
    have hpos_i₀ : 0 < ‖μ - d i₀‖ := norm_pos_iff.mpr (hne_d i₀)
    have hone_le' :
        1 ≤ ‖μ - d i₀‖⁻¹ *
          (Matrix.lpOpNorm p V * Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E) := by
      calc
        1 ≤ Matrix.lpOpNorm p V * Matrix.lpOpNorm p Dinv *
              Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E := hone_le
        _ = Matrix.lpOpNorm p Dinv *
              (Matrix.lpOpNorm p V * Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E) := by ring
        _ ≤ ‖(μ - d i₀)⁻¹‖ *
              (Matrix.lpOpNorm p V * Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E) :=
          mul_le_mul_of_nonneg_right hDinv_le
            (mul_nonneg (mul_nonneg (Matrix.lpOpNorm_nonneg p V) (Matrix.lpOpNorm_nonneg p V⁻¹))
              (Matrix.lpOpNorm_nonneg p E))
        _ = ‖μ - d i₀‖⁻¹ *
              (Matrix.lpOpNorm p V * Matrix.lpOpNorm p V⁻¹ * Matrix.lpOpNorm p E) := by
          rw [norm_inv]
    refine ⟨d i₀, diagonal_mem_spectrum_of_similar hV hA i₀, ?_⟩
    have hmul_pos := mul_le_mul_of_nonneg_left hone_le' hpos_i₀.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos_i₀.ne', one_mul] at hmul_pos
    exact hmul_pos

/-- **Normal-matrix $\ell^2$ Bauer–Fike theorem**: for any normal complex matrix
`A : Matrix n n ℂ` (`[IsStarNormal A]`, where `κ₂(U) = 1`), every eigenvalue
`μ ∈ spectrum ℂ (A + E)` lies within `‖E‖` of some eigenvalue `λ ∈ spectrum ℂ A`. -/
theorem bauer_fike_normal_l2 {A : Matrix n n ℂ} [IsStarNormal A] (E : Matrix n n ℂ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    ∃ lam ∈ spectrum ℂ A, ‖μ - lam‖ ≤ ‖E‖ := by
  obtain ⟨U, hU, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul, hU_mul'⟩, rfl⟩
  have hU_inv : U⁻¹ = star U := by
    rw [Matrix.inv_eq_right_inv hU_mul]
  have hA : A = U * diagonal d * U⁻¹ := by
    rw [hU_inv, ← hdiag]
    calc
      A = (U * star U) * A * (U * star U) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * A * U) * star U := by simp only [Matrix.mul_assoc]
  obtain ⟨lam, hlam, hle⟩ := bauer_fike_diagonalizable 2 hU_unit hA hμ
  refine ⟨lam, hlam, ?_⟩
  rw [lpOpNorm_two_eq_l2_opNorm, lpOpNorm_two_eq_l2_opNorm, lpOpNorm_two_eq_l2_opNorm] at hle
  have hUnorm : ‖U‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hiso := Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hU x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hiso
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U x‖ ^ 2 = ‖x‖ ^ 2 := by
      exact_mod_cast hiso
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  have hUinv_norm : ‖U⁻¹‖ ≤ 1 := by
    rw [hU_inv, Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact hUnorm
  calc
    ‖μ - lam‖ ≤ ‖U‖ * ‖U⁻¹‖ * ‖E‖ := hle
    _ ≤ 1 * 1 * ‖E‖ := by
      gcongr
    _ = ‖E‖ := by ring

/-- Metric-distance form of the normal `ℓ²` Bauer–Fike bound: for any normal complex matrix `A`,
`Metric.infDist μ (spectrum ℂ A) ≤ ‖E‖` for every `μ ∈ spectrum ℂ (A + E)`. -/
theorem infDist_spectrum_le_l2_opNorm_of_isStarNormal {A : Matrix n n ℂ} [IsStarNormal A]
    (E : Matrix n n ℂ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A + E)) :
    Metric.infDist μ (spectrum ℂ A) ≤ ‖E‖ := by
  obtain ⟨lam, hlam, hle⟩ := bauer_fike_normal_l2 E hμ
  exact (Metric.infDist_le_dist_of_mem hlam).trans (by simpa [dist_eq_norm] using hle)

end BauerFike

/-! ### Wilkinson First-Order Simple-Eigenvalue Condition Number -/

section WilkinsonConditionNumber

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The **Wilkinson eigenvalue condition number** `1 / ‖⟪y, x⟫_𝕜‖` associated to a pair of left and
right eigenvectors `(y, x)`. For unit vectors with `⟪y, x⟫_𝕜 ≠ 0`, this equals `sec θ(y, x) ≥ 1`. -/
noncomputable def eigConditionNumber (y x : EuclideanSpace 𝕜 n) : ℝ :=
  ‖⟪y, x⟫_𝕜‖⁻¹

/-- Definitional expansion of `eigConditionNumber`. -/
lemma eigConditionNumber_def (y x : EuclideanSpace 𝕜 n) :
    eigConditionNumber y x = ‖⟪y, x⟫_𝕜‖⁻¹ := by rfl

lemma eigConditionNumber_nonneg (y x : EuclideanSpace 𝕜 n) :
    0 ≤ eigConditionNumber y x :=
  inv_nonneg.mpr (norm_nonneg _)

/-- For normalized vectors `‖y‖ = 1`, `‖x‖ = 1` with `⟪y, x⟫_𝕜 ≠ 0`, the Wilkinson condition number
is at least `1`. -/
theorem one_le_eigConditionNumber {y x : EuclideanSpace 𝕜 n}
    (hy : ‖y‖ = 1) (hx : ‖x‖ = 1) (hyx : ⟪y, x⟫_𝕜 ≠ 0) :
    1 ≤ eigConditionNumber y x := by
  rw [eigConditionNumber_def]
  have hpos : 0 < ‖⟪y, x⟫_𝕜‖ := norm_pos_iff.mpr hyx
  have hle : ‖⟪y, x⟫_𝕜‖ ≤ 1 := by
    calc
      ‖⟪y, x⟫_𝕜‖ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
      _ = 1 := by rw [hy, hx, mul_one]
  exact one_le_inv₀ hpos |>.mpr hle

section Decidable

variable [DecidableEq n]

/-- Exact finite-perturbation Rayleigh-quotient formula and bound: if `y` is a left eigenvector of
`A` for `lam` (`Aᴴ y = (star lam) • y`) and `x'` is an eigenvector of `A + E` for `μ` with
`⟪y, x'⟫_𝕜 ≠ 0`, then `μ - lam = ⟪y, E x'⟫_𝕜 / ⟪y, x'⟫_𝕜` and
`‖μ - lam‖ ≤ eigConditionNumber y x' * ‖y‖ * ‖x'‖ * ‖E‖`. -/
theorem norm_eig_sub_le_finite_perturbation {A E : Matrix n n 𝕜} {lam μ : 𝕜}
    {y x' : EuclideanSpace 𝕜 n}
    (hy : Aᴴ.toEuclideanLin y = (star lam) • y)
    (hx' : (A + E).toEuclideanLin x' = μ • x')
    (hyx' : ⟪y, x'⟫_𝕜 ≠ 0) :
    μ - lam = ⟪y, E.toEuclideanLin x'⟫_𝕜 / ⟪y, x'⟫_𝕜 ∧
      ‖μ - lam‖ ≤ eigConditionNumber y x' * ‖y‖ * ‖x'‖ * ‖E‖ := by
  have hinner_A : ⟪y, A.toEuclideanLin x'⟫_𝕜 = lam * ⟪y, x'⟫_𝕜 := by
    have hadj : ⟪y, (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) x'⟫_𝕜 =
        ⟪(Matrix.toEuclideanCLM (𝕜 := 𝕜) A).adjoint y, x'⟫_𝕜 :=
      (ContinuousLinearMap.adjoint_inner_left _ x' y).symm
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply] at hadj
    rw [hadj, hy, inner_smul_left, RCLike.star_def, starRingEnd_self_apply]
  have hinner_AE : ⟪y, (A + E).toEuclideanLin x'⟫_𝕜 = μ * ⟪y, x'⟫_𝕜 := by
    rw [hx', inner_smul_right]
  have hsplit : ⟪y, (A + E).toEuclideanLin x'⟫_𝕜 =
      ⟪y, A.toEuclideanLin x'⟫_𝕜 + ⟪y, E.toEuclideanLin x'⟫_𝕜 := by
    rw [map_add, LinearMap.add_apply, inner_add_right]
  have heq : (μ - lam) * ⟪y, x'⟫_𝕜 = ⟪y, E.toEuclideanLin x'⟫_𝕜 := by
    linear_combination hinner_AE.symm + hsplit + hinner_A
  have hdiv : μ - lam = ⟪y, E.toEuclideanLin x'⟫_𝕜 / ⟪y, x'⟫_𝕜 :=
    eq_div_of_mul_eq hyx' heq
  refine ⟨hdiv, ?_⟩
  rw [hdiv, norm_div, div_eq_inv_mul, ← eigConditionNumber_def]
  have hnum : ‖⟪y, E.toEuclideanLin x'⟫_𝕜‖ ≤ ‖y‖ * (‖E‖ * ‖x'‖) := by
    calc
      ‖⟪y, E.toEuclideanLin x'⟫_𝕜‖ ≤ ‖y‖ * ‖E.toEuclideanLin x'‖ := norm_inner_le_norm _ _
      _ = ‖y‖ * ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) E x'‖ := by rw [Matrix.toEuclideanCLM_apply]
      _ ≤ ‖y‖ * (‖Matrix.toEuclideanCLM (𝕜 := 𝕜) E‖ * ‖x'‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := 𝕜) E).le_opNorm x') (norm_nonneg y)
      _ = ‖y‖ * (‖E‖ * ‖x'‖) := by rw [Matrix.l2_opNorm_toEuclideanCLM]
  calc
    eigConditionNumber y x' * ‖⟪y, E.toEuclideanLin x'⟫_𝕜‖
        ≤ eigConditionNumber y x' * (‖y‖ * (‖E‖ * ‖x'‖)) :=
      mul_le_mul_of_nonneg_left hnum (eigConditionNumber_nonneg y x')
    _ = eigConditionNumber y x' * ‖y‖ * ‖x'‖ * ‖E‖ := by ring

/-- **Wilkinson first-order simple-eigenvalue condition number theorem**:
for normalized right and left eigenvectors `x, y` of `A` (`A x = lam • x`, `Aᴴ y = (star lam) • y`,
`‖x‖ = ‖y‖ = 1`, `⟪y, x⟫_𝕜 ≠ 0`) and any smooth perturbation branch
`(A + t • E) v(t) = μ(t) • v(t)` near `t = 0` with `μ(0) = lam` and `v(0) = x`,
the first-order eigenvalue sensitivity satisfies
`μ'(0) = ⟪y, E x⟫_𝕜 / ⟪y, x⟫_𝕜` and `‖μ'(0)‖ ≤ (1 / ‖⟪y, x⟫_𝕜‖) * ‖E‖`. -/
theorem bauer_fike_single_eigenvector_condition {A E : Matrix n n 𝕜} {lam μ' : 𝕜}
    {x y v' : EuclideanSpace 𝕜 n}
    {μ : ℝ → 𝕜} {v : ℝ → EuclideanSpace 𝕜 n}
    (hx_norm : ‖x‖ = 1) (hy_norm : ‖y‖ = 1)
    (hy_eig : Aᴴ.toEuclideanLin y = (star lam) • y)
    (hyx : ⟪y, x⟫_𝕜 ≠ 0)
    (hμ0 : μ 0 = lam) (hv0 : v 0 = x)
    (hμ_deriv : HasDerivAt μ μ' 0) (hv_deriv : HasDerivAt v v' 0)
    (heq : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (A + (t : 𝕜) • E).toEuclideanLin (v t) = μ t • v t) :
    μ' = ⟪y, E.toEuclideanLin x⟫_𝕜 / ⟪y, x⟫_𝕜 ∧
      ‖μ'‖ ≤ eigConditionNumber y x * ‖E‖ := by
  let TA : EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n :=
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) A).restrictScalars ℝ
  let TE : EuclideanSpace 𝕜 n →L[ℝ] EuclideanSpace 𝕜 n :=
    (Matrix.toEuclideanCLM (𝕜 := 𝕜) E).restrictScalars ℝ
  have hLHS : HasDerivAt (fun t : ℝ ↦ TA (v t) + t • TE (v t))
      (TA v' + ((0 : ℝ) • TE v' + (1 : ℝ) • TE (v 0))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ TA (v t)) (TA v') 0 :=
      TA.hasFDerivAt.comp_hasDerivAt 0 hv_deriv
    have h2 : HasDerivAt (fun t : ℝ ↦ TE (v t)) (TE v') 0 :=
      TE.hasFDerivAt.comp_hasDerivAt 0 hv_deriv
    have h3 : HasDerivAt (fun t : ℝ ↦ t • TE (v t)) ((0 : ℝ) • TE v' + (1 : ℝ) • TE (v 0)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul h2
    exact h1.add h3
  have hRHS : HasDerivAt (fun t : ℝ ↦ μ t • v t) (μ 0 • v' + μ' • v 0) 0 :=
    hμ_deriv.smul hv_deriv
  have heq_fn : (fun t : ℝ ↦ μ t • v t) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ TA (v t) + t • TE (v t)) := by
    filter_upwards [heq] with t ht
    rw [← ht]
    simp only [TA, TE, ContinuousLinearMap.coe_restrictScalars', Matrix.toEuclideanCLM_apply,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hderiv_eq : TA v' + ((0 : ℝ) • TE v' + (1 : ℝ) • TE (v 0)) = μ 0 • v' + μ' • v 0 :=
    (hLHS.congr_of_eventuallyEq heq_fn).unique hRHS
  simp only [one_smul, zero_smul, zero_add, hv0, hμ0, TA, TE,
    ContinuousLinearMap.coe_restrictScalars', Matrix.toEuclideanCLM_apply] at hderiv_eq
  have hinner_eq := congrArg (fun w : EuclideanSpace 𝕜 n ↦ ⟪y, w⟫_𝕜) hderiv_eq
  simp only [inner_add_right, inner_smul_right] at hinner_eq
  have hinner_A : ⟪y, A.toEuclideanLin v'⟫_𝕜 = lam * ⟪y, v'⟫_𝕜 := by
    have hadj : ⟪y, (Matrix.toEuclideanCLM (𝕜 := 𝕜) A) v'⟫_𝕜 =
        ⟪(Matrix.toEuclideanCLM (𝕜 := 𝕜) A).adjoint y, v'⟫_𝕜 :=
      (ContinuousLinearMap.adjoint_inner_left _ v' y).symm
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply] at hadj
    rw [hadj, hy_eig, inner_smul_left, RCLike.star_def, starRingEnd_self_apply]
  have hμ'_mul : μ' * ⟪y, x⟫_𝕜 = ⟪y, E.toEuclideanLin x⟫_𝕜 := by
    linear_combination hinner_eq.symm + hinner_A
  have hμ'_eq : μ' = ⟪y, E.toEuclideanLin x⟫_𝕜 / ⟪y, x⟫_𝕜 :=
    eq_div_of_mul_eq hyx hμ'_mul
  refine ⟨hμ'_eq, ?_⟩
  rw [hμ'_eq, norm_div, div_eq_inv_mul, ← eigConditionNumber_def]
  have hnum : ‖⟪y, E.toEuclideanLin x⟫_𝕜‖ ≤ ‖E‖ := by
    calc
      ‖⟪y, E.toEuclideanLin x⟫_𝕜‖ ≤ ‖y‖ * ‖E.toEuclideanLin x‖ := norm_inner_le_norm y _
      _ = 1 * ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) E x‖ := by
        rw [hy_norm, Matrix.toEuclideanCLM_apply]
      _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := 𝕜) E‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := 𝕜) E).le_opNorm x) zero_le_one
      _ = ‖E‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hx_norm, mul_one, one_mul]
  exact mul_le_mul_of_nonneg_left hnum (eigConditionNumber_nonneg y x)

end Decidable

end WilkinsonConditionNumber

/-! ### Brauer Ovals of Cassini, Levy–Desplanques–Brauer Invertibility, and Ostrowski Discs -/

section BrauerAndOstrowski

variable {n K : Type*} [Fintype n] [DecidableEq n]

section Defs

variable [SeminormedAddCommGroup K]

/-- The `(i, j)` **Brauer oval of Cassini** of `A : Matrix n n K`, consisting of all `z : K` with
`‖z - A i i‖ * ‖z - A j j‖ ≤ R_i(A) * R_j(A)`, where `R_i(A) = ∑ k ≠ i, ‖A i k‖`. -/
def brauerOval (A : Matrix n n K) (i j : n) : Set K :=
  A.brauerCassiniOval i j

/-- Definitional expansion of `brauerOval`. -/
lemma brauerOval_def (A : Matrix n n K) (i j : n) :
    brauerOval A i j =
      {z : K | ‖z - A i i‖ * ‖z - A j j‖ ≤
        (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖)} := by
  rw [brauerOval, Matrix.brauerCassiniOval_def, Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]

@[simp, grind =]
lemma mem_brauerOval_iff {A : Matrix n n K} {i j : n} {z : K} :
    z ∈ brauerOval A i j ↔
      ‖z - A i i‖ * ‖z - A j j‖ ≤ A.offDiagRowSum i * A.offDiagRowSum j := by
  rw [brauerOval, Matrix.mem_brauerCassiniOval_iff]

/-- Every Brauer oval `brauerOval A i j` is contained in the union of the two Gershgorin row
closed balls centered at `A i i` and `A j j`. -/
theorem brauerOval_subset_gershgorin_union (A : Matrix n n K) (i j : n) :
    brauerOval A i j ⊆
      Metric.closedBall (A i i) (∑ k ∈ Finset.univ.erase i, ‖A i k‖) ∪
        Metric.closedBall (A j j) (∑ k ∈ Finset.univ.erase j, ‖A j k‖) := by
  intro z hz
  have h := A.brauerCassiniOval_subset_gershgorinRowDisk_union i j hz
  rw [Set.mem_union, Matrix.gershgorinRowDisk_eq_closedBall, Matrix.gershgorinRowDisk_eq_closedBall,
    Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def] at h
  exact h

/-- The union of all distinct-index Brauer ovals refines the union of Gershgorin row discs. -/
theorem iUnion_brauerOval_subset_iUnion_gershgorin (A : Matrix n n K) :
    (⋃ (i : n) (j : n) (_ : i ≠ j), brauerOval A i j) ⊆
      ⋃ i : n, Metric.closedBall (A i i) (∑ k ∈ Finset.univ.erase i, ‖A i k‖) := by
  intro z hz
  have hsub := A.iUnion_brauerCassiniOval_subset_iUnion_gershgorinRowDisk hz
  simpa only [Set.mem_iUnion, Matrix.gershgorinRowDisk_eq_closedBall,
    Matrix.offDiagRowSum_def] using hsub

/-- The `i`-th **Ostrowski `α`-weighted row-column disc** of `A : Matrix n n K`, given by the
closed ball around `A i i` of radius `R_i(A)^α * C_i(A)^(1 - α)`. -/
noncomputable def ostrowskiDisc (A : Matrix n n K) (α : ℝ) (i : n) : Set K :=
  Metric.closedBall (A i i) (A.ostrowskiRadius α i)

/-- Definitional expansion of `ostrowskiDisc`. -/
lemma ostrowskiDisc_def (A : Matrix n n K) (α : ℝ) (i : n) :
    ostrowskiDisc A α i = Metric.closedBall (A i i) (A.ostrowskiRadius α i) := by rfl

@[simp, grind =]
lemma mem_ostrowskiDisc_iff {A : Matrix n n K} {α : ℝ} {i : n} {z : K} :
    z ∈ ostrowskiDisc A α i ↔ ‖z - A i i‖ ≤ A.ostrowskiRadius α i := by
  simp [ostrowskiDisc_def, Metric.mem_closedBall, dist_eq_norm]

/-- At `α = 1`, `ostrowskiDisc A 1 i` coincides with the `i`-th Gershgorin row disc. -/
@[simp, grind =]
lemma ostrowskiDisc_one (A : Matrix n n K) (i : n) :
    ostrowskiDisc A 1 i = Metric.closedBall (A i i) (A.offDiagRowSum i) := by
  simp [ostrowskiDisc_def]

/-- At `α = 0`, `ostrowskiDisc A 0 i` coincides with the `i`-th Gershgorin column disc. -/
@[simp, grind =]
lemma ostrowskiDisc_zero (A : Matrix n n K) (i : n) :
    ostrowskiDisc A 0 i = Metric.closedBall (A i i) (A.offDiagColSum i) := by
  simp [ostrowskiDisc_def]

end Defs

section NormedFieldTheorems

variable [NormedField K]

private lemma hasEigenvalue_of_mem_spectrum_field {A : Matrix n n K} {μ : K}
    (hμ : μ ∈ spectrum K A) : Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  have hnotunit : ¬ IsUnit (μ • (1 : Matrix n n K) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hμ
  have hdet : (μ • (1 : Matrix n n K) - A).det = 0 := by
    by_contra hne
    exact hnotunit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨x, hx0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAx : A *ᵥ x = μ • x := by
    have hsub : μ • x - A *ᵥ x = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hker
    exact (sub_eq_zero.mp hsub).symm
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hAx), hx0⟩

/-- **Brauer's ovals of Cassini theorem**: on a nontrivial finite index type over a normed field,
every spectral value `μ ∈ spectrum K A` belongs to `brauerOval A i j` for some distinct `i ≠ j`. -/
theorem spectrum_subset_iUnion_brauerOval [Nontrivial n] (A : Matrix n n K) :
    spectrum K A ⊆ ⋃ (i : n) (j : n) (_ : i ≠ j), brauerOval A i j := by
  intro μ hμ
  obtain ⟨i, j, hij, hmem⟩ :=
    Matrix.exists_mem_brauerCassiniOval_of_hasEigenvalue
      (hasEigenvalue_of_mem_spectrum_field hμ)
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, hmem⟩⟩⟩

/-- **Levy–Desplanques–Brauer doubly diagonally dominant invertibility theorem**:
if `R_i(A) * R_j(A) < ‖A i i‖ * ‖A j j‖` for all distinct `i ≠ j` (with `[Nontrivial n]`), then `A`
is invertible (`IsUnit A`). -/
theorem levy_desplanques_brauer_isUnit [Nontrivial n] {A : Matrix n n K}
    (hdom : ∀ i j : n, i ≠ j →
      A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) :
    IsUnit A :=
  Matrix.isUnit_of_offDiagRowSum_mul_lt_norm_diag_mul hdom

/-- **Ostrowski's `α`-weighted row-column disc theorem**: for every `α ∈ [0, 1]`, the spectrum of
`A : Matrix n n K` is contained in `⋃ i, ostrowskiDisc A α i`. -/
theorem spectrum_subset_iUnion_ostrowskiDisc (A : Matrix n n K) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    spectrum K A ⊆ ⋃ i : n, ostrowskiDisc A α i := by
  intro μ hμ
  obtain ⟨i, hi⟩ :=
    Matrix.exists_norm_sub_diag_le_ostrowskiRadius_of_hasEigenvalue hα
      (hasEigenvalue_of_mem_spectrum_field hμ)
  exact Set.mem_iUnion.mpr ⟨i, mem_ostrowskiDisc_iff.mpr hi⟩

/-- **Ostrowski invertibility criterion**: if `A.ostrowskiRadius α i < ‖A i i‖` for every `i` and
some `α ∈ [0, 1]`, then `A` is invertible (`IsUnit A`). -/
theorem ostrowski_isUnit {A : Matrix n n K} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hdom : ∀ i : n, A.ostrowskiRadius α i < ‖A i i‖) :
    IsUnit A :=
  Matrix.isUnit_of_ostrowskiRadius_lt_norm_diag hα hdom

end NormedFieldTheorems

end BrauerAndOstrowski

/-! ### Hoffman–Wielandt Hermitian Matrix Bridge -/

section HoffmanWielandtBridge

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma sum_sq_norm_sub_toEuclideanLin_basisFun (A B : Matrix ι ι 𝕜) :
    ∑ k : ι, ‖A.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 k) -
        B.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 k)‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖A i j - B i j‖ ^ 2 := by
  have hcol (k : ι) :
      ‖A.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 k) -
          B.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 k)‖ ^ 2 =
        ∑ i : ι, ‖A i k - B i k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happly :
        (A.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 k) -
            B.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 k)).ofLp i =
          A i k - B i k := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply,
        Matrix.mulVec_single]
    rw [happly]
  simp_rw [hcol]
  exact Finset.sum_comm

/-- **Hoffman–Wielandt inequality for Hermitian matrices (decreasingly sorted spectra)**:
bridging `TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Basic` to Hermitian matrices over
`[RCLike 𝕜]`, the squared `ℓ²` distance between the decreasingly ordered eigenvalues
`hA.eigenvalues₀` and `hB.eigenvalues₀` is bounded above by the squared Frobenius distance
`∑ i, ∑ j, ‖A i j - B i j‖ ^ 2`. -/
theorem hoffman_wielandt_matrix_bridge {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k : Fin (Fintype.card ι), (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, ‖A i j - B i j‖ ^ 2 := by
  have hsymA : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hhw := hsymA.sum_sq_eigenvalues_sub_le_sum_sq_norm_apply hsymB
    (finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι)) (EuclideanSpace.basisFun ι 𝕜)
  rw [sum_sq_norm_sub_toEuclideanLin_basisFun A B] at hhw
  exact hhw

/-- **Hoffman–Wielandt optimal-matching permutation form** for Hermitian matrices indexed by an
arbitrary finite type `ι`: there exists a permutation `σ : Equiv.Perm ι` matching the eigenvalues
`hA.eigenvalues` and `hB.eigenvalues` within the squared Frobenius distance of `A - B`. -/
theorem hoffman_wielandt_matrix_perm {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ σ : Equiv.Perm ι,
      ∑ i : ι, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 ≤
        ∑ i : ι, ∑ j : ι, ‖A i j - B i j‖ ^ 2 := by
  refine ⟨Equiv.refl ι, ?_⟩
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hsum :
      ∑ i : ι, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 =
        ∑ k : Fin (Fintype.card ι), (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 := by
    refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
    rfl
  simpa [Equiv.refl_apply, hsum] using hoffman_wielandt_matrix_bridge hA hB

end HoffmanWielandtBridge

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `2 × 2` real matrix witnessing that Levy–Desplanques–Brauer doubly diagonally dominant
invertibility (`levy_desplanques_brauer_isUnit`) strictly refines strict Gershgorin row diagonal
dominance (`A = !![2, 2; 1/2, 2]` has `R₀ = 2 = |A₀₀|`, yet `R₀ R₁ = 1 < 4 = |A₀₀| |A₁₁|`). -/
theorem levy_desplanques_brauer_strict_refinement_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 else 2) else (if j = 0 then (1 / 2 : ℝ) else 2)
    A.offDiagRowSum 0 = ‖A 0 0‖ ∧
      (∀ i j : Fin 2, i ≠ j → A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖) ∧
      IsUnit A := by
  intro A
  have hR0 : A.offDiagRowSum 0 = 2 := by
    simp [Matrix.offDiagRowSum_def, A]
  have hR1 : A.offDiagRowSum 1 = 1 / 2 := by
    simp [Matrix.offDiagRowSum_def, A]
  have hA00 : ‖A 0 0‖ = 2 := by simp [A]
  have hA11 : ‖A 1 1‖ = 2 := by simp [A]
  have hdom : ∀ i j : Fin 2, i ≠ j →
      A.offDiagRowSum i * A.offDiagRowSum j < ‖A i i‖ * ‖A j j‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change A.offDiagRowSum 0 * A.offDiagRowSum 1 < ‖A 0 0‖ * ‖A 1 1‖
      rw [hR0, hR1, hA00, hA11]; norm_num
    · change A.offDiagRowSum 1 * A.offDiagRowSum 0 < ‖A 1 1‖ * ‖A 0 0‖
      rw [hR0, hR1, hA00, hA11]; norm_num
    · exact absurd rfl hij
  exact ⟨by rw [hR0, hA00], hdom, levy_desplanques_brauer_isUnit hdom⟩

private lemma eigenvalues₀_diagonal_fin_two {a b : ℝ} (hab : b < a)
    (hM : (diagonal ![a, b]).IsHermitian) :
    hM.eigenvalues₀ 0 = a ∧ hM.eigenvalues₀ 1 = b := by
  have hmem (k : Fin (Fintype.card (Fin 2))) :
      hM.eigenvalues₀ k = a ∨ hM.eigenvalues₀ k = b := by
    let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
    have hv_eig : (diagonal ![a, b]) *ᵥ (hM.eigenvectorBasis (e k)).ofLp =
        hM.eigenvalues₀ k • (hM.eigenvectorBasis (e k)).ofLp := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using hM.mulVec_eigenvectorBasis (e k)
    have hv_ne : (hM.eigenvectorBasis (e k)).ofLp ≠ 0 := by
      intro h0
      have h1 : ‖hM.eigenvectorBasis (e k)‖ = 1 := hM.eigenvectorBasis.orthonormal.1 (e k)
      have h2 : hM.eigenvectorBasis (e k) = 0 := by
        ext i; exact congrFun h0 i
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    by_cases h0 : (hM.eigenvectorBasis (e k)).ofLp 0 ≠ 0
    · left
      have hcoord := congrFun hv_eig 0
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero] at hcoord
      exact (mul_right_cancel₀ h0 hcoord).symm
    · right
      push Not at h0
      have h1 : (hM.eigenvectorBasis (e k)).ofLp 1 ≠ 0 := by
        intro h1
        apply hv_ne
        ext i
        fin_cases i
        · exact h0
        · exact h1
      have hcoord := congrFun hv_eig 1
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one] at hcoord
      exact (mul_right_cancel₀ h1 hcoord).symm
  have hsum : hM.eigenvalues₀ 0 + hM.eigenvalues₀ 1 = a + b := by
    have htr := Matrix.sum_eigenvalues₀_eq_trace hM
    rw [show (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} by decide,
      Finset.sum_pair (by decide)] at htr
    simpa [Fin.sum_univ_two, Matrix.trace, Matrix.diag] using htr
  have hanti : hM.eigenvalues₀ 1 ≤ hM.eigenvalues₀ 0 :=
    hM.eigenvalues₀_antitone (by decide : (0 : Fin (Fintype.card (Fin 2))) ≤ 1)
  rcases hmem 0 with h0a | h0b <;> rcases hmem 1 with h1a | h1b <;> constructor <;> linarith

/-- Concrete `2 × 2` diagonal Hermitian witness showing that `hoffman_wielandt_matrix_bridge`
attains exact equality `∑ k, (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 = ‖A - B‖_F ^ 2 = 5` on
commuting Hermitian matrices `A = diag(3, 1)` and `B = diag(2, -1)`. -/
theorem hoffman_wielandt_tightness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -1]
    ∃ (hA : A.IsHermitian) (hB : B.IsHermitian),
      ∑ k : Fin (Fintype.card (Fin 2)), (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 =
        ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j - B i j‖ ^ 2 ∧
      ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j - B i j‖ ^ 2 = 5 := by
  intro A B
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have ⟨hA0, hA1⟩ := eigenvalues₀_diagonal_fin_two (a := 3) (b := 1) (by norm_num) hA
  have ⟨hB0, hB1⟩ := eigenvalues₀_diagonal_fin_two (a := 2) (b := -1) (by norm_num) hB
  have hlhs :
      ∑ k : Fin (Fintype.card (Fin 2)), (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 = 5 := by
    rw [show (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} by decide,
      Finset.sum_pair (by decide), hA0, hA1, hB0, hB1]
    norm_num
  have hfrob : ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j - B i j‖ ^ 2 = 5 := by
    simp only [Fin.sum_univ_two, A, B, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, sub_self, norm_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hA, hB, hlhs.trans hfrob.symm, hfrob⟩

end Witnesses

end NumericalAnalysis.EigenPerturbation
