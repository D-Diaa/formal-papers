/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Analysis.Matrix.SymmVec
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Variational Largest Eigenvalue, Symmetric Subdifferentials, and Affine Matrix-Pencil Pullbacks

This module develops the variational largest eigenvalue `Matrix.maxEigenvalue` dual to
`Matrix.minEigenvalue` from `PaperLib.Analysis.Matrix.MinEigenvalueViscosity`, global convexity
and concavity of extreme eigenvalues, explicit rank-one outer-product subgradients in
`TauCeti.subdifferential` on the symmetric matrix subspace
`selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)`, pullback convexity and subdifferential
calculus along symmetric affine matrix pencils `Matrix.symmAffinePencil`, and concrete `Fin 2`
non-diagonal attainment and sharpness witnesses.

## Main declarations

* `Matrix.maxEigenvalue`, `Matrix.maxEigenvalue_def`,
  `Matrix.maxEigenvalue_eq_neg_minEigenvalue_neg`, `Matrix.minEigenvalue_eq_neg_maxEigenvalue_neg`,
  `Matrix.maxEigenvalue_neg`, `Matrix.minEigenvalue_neg`: variational supremum of the Rayleigh
  quotient and exact negation duality with `Matrix.minEigenvalue`.
* `Matrix.dotProduct_le_maxEigenvalue`, `Matrix.dotProduct_le_maxEigenvalue_mul`,
  `Matrix.minEigenvalue_le_maxEigenvalue`, `Matrix.exists_unit_dotProduct_eq_maxEigenvalue`,
  `Matrix.maxEigenvalue_eq_sup'_eigenvalues`, `Matrix.maxEigenvalue_eq_isHermitian_maxEigenvalue`:
  Rayleigh upper bounds, compactness attainment on the unit sphere, and spectral identification.
* `Matrix.maxEigenvalue_add_smul_one`, `Matrix.maxEigenvalue_smul_of_nonneg`,
  `Matrix.maxEigenvalue_zero`, `Matrix.maxEigenvalue_one`, `Matrix.maxEigenvalue_diagonal`,
  `Matrix.maxEigenvalue_conj_orthogonal`, `Matrix.abs_maxEigenvalue_sub_le`,
  `Matrix.continuous_maxEigenvalue`, `Matrix.maxEigenvalue_add_le`, `Matrix.le_minEigenvalue_add`,
  `Matrix.convexOn_maxEigenvalue`, `Matrix.concaveOn_minEigenvalue`,
  `Matrix.convexOn_neg_minEigenvalue`: algebraic, orthogonal, Lipschitz, and convexity properties.
* `Matrix.trace_symmVecMulVec_mul`, `Matrix.inner_symmVecMulVec_left`,
  `Matrix.inner_symmVecMulVec_right`, `Matrix.convexOn_maxEigenvalue_selfAdjoint`,
  `Matrix.concaveOn_minEigenvalue_selfAdjoint`, `Matrix.convexOn_neg_minEigenvalue_selfAdjoint`,
  `Matrix.symmVecMulVec_mem_subdifferential_maxEigenvalue`,
  `Matrix.symmVecMulVec_mem_subdifferential_maxEigenvalue_of_mulVec`,
  `Matrix.neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue`,
  `Matrix.neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_of_mulVec`,
  `Matrix.nonempty_subdifferential_maxEigenvalue`,
  `Matrix.nonempty_subdifferential_neg_minEigenvalue`: rank-one outer-product subgradients on
  symmetric matrices.
* `Matrix.symmAffinePencil`, `Matrix.symmAffinePencil_def`, `Matrix.coe_symmAffinePencil`,
  `Matrix.mem_subdifferential_symmAffinePencil`, `Matrix.convexOn_maxEigenvalue_symmAffinePencil`,
  `Matrix.concaveOn_minEigenvalue_symmAffinePencil`,
  `Matrix.convexOn_neg_minEigenvalue_symmAffinePencil`,
  `Matrix.symmVecMulVec_mem_subdifferential_maxEigenvalue_symmAffinePencil`,
  `Matrix.symmVecMulVec_mem_subdifferential_maxEigenvalue_symmAffinePencil_of_mulVec`,
  `Matrix.neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_symmAffinePencil`,
  `Matrix.neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_symmAffinePencil_of_mulVec`:
  affine matrix-pencil convexity and rank-one pullback subdifferential formulas.
* `Matrix.eigenSubdiff_witness_fin_two`, `Matrix.eigenSubdiff_pencil_witness_fin_two`,
  `Matrix.not_symmVecMulVec_mem_subdifferential_maxEigenvalue_unnormalized`,
  `Matrix.not_symmVecMulVec_mem_subdifferential_maxEigenvalue_of_minVec`: non-diagonal `Fin 2`
  attainment and sharpness witnesses.
-/

public section

open Filter Topology
open scoped Matrix Pointwise RealInnerProductSpace

namespace Matrix

/-! ### Variational Largest Eigenvalue and Duality -/

section MaxEigenvalue

variable {d : ℕ}

/-- The largest Rayleigh quotient (and, for symmetric matrices, largest eigenvalue) of a real
`d × d` matrix, coinciding with `0` when `d = 0`. -/
noncomputable def maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup (Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ (A *ᵥ v.1))

/-- Definitional unfolding of `Matrix.maxEigenvalue`. -/
theorem maxEigenvalue_def (A : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue A =
      sSup (Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ (A *ᵥ v.1)) := by
  rw [maxEigenvalue]

private lemma rayleighRange_neg (A : Matrix (Fin d) (Fin d) ℝ) :
    (Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ ((-A) *ᵥ v.1)) =
      -(Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ (A *ᵥ v.1)) := by
  ext r
  simp only [Set.mem_range, Set.mem_neg, neg_mulVec, dotProduct_neg]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by linarith⟩, fun ⟨v, hv⟩ ↦ ⟨v, by linarith⟩⟩

/-- Negation duality between `Matrix.maxEigenvalue` and `Matrix.minEigenvalue` for all `d : ℕ`. -/
theorem maxEigenvalue_eq_neg_minEigenvalue_neg (A : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue A = -minEigenvalue (-A) := by
  rw [maxEigenvalue_def, minEigenvalue_def, rayleighRange_neg, Real.sInf_neg, neg_neg]

/-- Negation duality expressing `Matrix.minEigenvalue` via `Matrix.maxEigenvalue` for all
`d : ℕ`. -/
theorem minEigenvalue_eq_neg_maxEigenvalue_neg (A : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue A = -maxEigenvalue (-A) := by
  have h := maxEigenvalue_eq_neg_minEigenvalue_neg (-A)
  rw [neg_neg] at h
  linarith

/-- Negating a real matrix negates and swaps extreme eigenvalues:
`maxEigenvalue (-A) = -minEigenvalue A`. -/
@[simp, grind =]
theorem maxEigenvalue_neg (A : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue (-A) = -minEigenvalue A := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg, neg_neg]

/-- Negating a real matrix negates and swaps extreme eigenvalues:
`minEigenvalue (-A) = -maxEigenvalue A`. -/
@[simp, grind =]
theorem minEigenvalue_neg (A : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue (-A) = -maxEigenvalue A := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg, neg_neg]

/-- For any unit vector `v` (`v ⬝ᵥ v = 1`), `v ⬝ᵥ (A *ᵥ v) ≤ maxEigenvalue A`. -/
theorem dotProduct_le_maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
    v ⬝ᵥ (A *ᵥ v) ≤ maxEigenvalue A := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg]
  have h := minEigenvalue_le_dotProduct (-A) hv
  rw [neg_mulVec, dotProduct_neg] at h
  linarith

/-- Quadratic-form upper bound: `v ⬝ᵥ (A *ᵥ v) ≤ maxEigenvalue A * (v ⬝ᵥ v)` for every
`v : Fin d → ℝ`. -/
theorem dotProduct_le_maxEigenvalue_mul (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ maxEigenvalue A * (v ⬝ᵥ v) := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg]
  have h := minEigenvalue_mul_dotProduct_le (-A) v
  rw [neg_mulVec, dotProduct_neg] at h
  linarith

/-- For every finite square real matrix, `minEigenvalue A ≤ maxEigenvalue A`. -/
theorem minEigenvalue_le_maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue A ≤ maxEigenvalue A := by
  by_cases hd : d = 0
  · subst hd
    have hempty :
        (Set.range fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ (A *ᵥ v.1)) = ∅ := by
      ext r
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro ⟨v, hv⟩
      simp [dotProduct] at hv
    rw [minEigenvalue_def, maxEigenvalue_def, hempty, Real.sInf_empty, Real.sSup_empty]
  · have : NeZero d := ⟨hd⟩
    have hv : (Pi.single 0 (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    exact (minEigenvalue_le_dotProduct A hv).trans (dotProduct_le_maxEigenvalue A hv)

section NonzeroDim

variable [NeZero d]

/-- Compactness of the unit sphere guarantees a unit vector attaining `maxEigenvalue A`. -/
theorem exists_unit_dotProduct_eq_maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ v : Fin d → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (A *ᵥ v) = maxEigenvalue A := by
  obtain ⟨v, hv, hveq⟩ := exists_unit_dotProduct_eq_minEigenvalue (-A)
  refine ⟨v, hv, ?_⟩
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg, ← hveq, neg_mulVec, dotProduct_neg, neg_neg]

/-- For a real symmetric matrix `A`, `maxEigenvalue A` equals the supremum of its spectral
eigenvalues `hA.eigenvalues`. -/
theorem maxEigenvalue_eq_sup'_eigenvalues {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    maxEigenvalue A = Finset.sup' Finset.univ Finset.univ_nonempty hA.eigenvalues := by
  apply le_antisymm
  · obtain ⟨v, hv, hveq⟩ := exists_unit_dotProduct_eq_maxEigenvalue A
    rw [← hveq]
    let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
    let lam : Fin d → ℝ := hA.eigenvalues
    have hU : U * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    have hspec : A = U * Matrix.diagonal lam * Uᵀ := hA.spectral_theorem
    let w : Fin d → ℝ := Uᵀ *ᵥ v
    have hw_unit : w ⬝ᵥ w = 1 := by
      calc w ⬝ᵥ w
          = ((Uᵀ *ᵥ v) ᵥ* Uᵀ) ⬝ᵥ v := dotProduct_mulVec (Uᵀ *ᵥ v) Uᵀ v
        _ = (U *ᵥ (Uᵀ *ᵥ v)) ⬝ᵥ v := by rw [vecMul_transpose]
        _ = ((U * Uᵀ) *ᵥ v) ⬝ᵥ v := by rw [mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hU, one_mulVec]
        _ = 1 := hv
    have hquad : v ⬝ᵥ (A *ᵥ v) = ∑ i, lam i * (w i * w i) := by
      calc v ⬝ᵥ (A *ᵥ v)
          = v ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ v))) := by
              rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := dotProduct_mulVec v U _
        _ = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by rw [← mulVec_transpose]
        _ = ∑ i, lam i * (w i * w i) := by
              simp only [dotProduct, mulVec_diagonal]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad]
    have hle_sup : ∑ i, lam i * (w i * w i) ≤
        ∑ i, Finset.sup' Finset.univ Finset.univ_nonempty lam * (w i * w i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i)) (mul_self_nonneg (w i))
    have hsup_eq : ∑ i, Finset.sup' Finset.univ Finset.univ_nonempty lam * (w i * w i) =
        Finset.sup' Finset.univ Finset.univ_nonempty lam := by
      rw [← Finset.mul_sum]
      change Finset.sup' Finset.univ Finset.univ_nonempty lam * (w ⬝ᵥ w) = _
      rw [hw_unit, mul_one]
    exact hsup_eq ▸ hle_sup
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    let v : Fin d → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv_unit : v ⬝ᵥ v = 1 := by
      have horth := real_inner_self_eq_norm_sq (hA.eigenvectorBasis i)
      rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
      exact horth
    have hv_eig : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
    have hval : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues i := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
    exact hval ▸ dotProduct_le_maxEigenvalue A hv_unit

/-- For a real symmetric matrix in nonzero dimension, `maxEigenvalue A` coincides with
`IsHermitian.maxEigenvalue`. -/
theorem maxEigenvalue_eq_isHermitian_maxEigenvalue {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    maxEigenvalue A = hA.maxEigenvalue := by
  rw [maxEigenvalue_eq_sup'_eigenvalues hA, hA.maxEigenvalue_eq_sSup_range]
  have hgreatest : IsGreatest (Set.range hA.eigenvalues)
      (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues) :=
    ⟨by
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
      exact ⟨i, hi.symm⟩,
    fun _ ⟨i, hi⟩ ↦ hi ▸ Finset.le_sup' _ (Finset.mem_univ i)⟩
  exact hgreatest.csSup_eq.symm

/-- Shifting a matrix by `c • 1` shifts `maxEigenvalue` by `c`. -/
theorem maxEigenvalue_add_smul_one (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    maxEigenvalue (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) = maxEigenvalue A + c := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg,
    show -(A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) = -A + (-c) • 1 by module,
    minEigenvalue_add_smul_one, maxEigenvalue_eq_neg_minEigenvalue_neg]
  ring

/-- Scaling a matrix by a nonnegative scalar `c ≥ 0` scales `maxEigenvalue` by `c`. -/
theorem maxEigenvalue_smul_of_nonneg (A : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    maxEigenvalue (c • A) = c * maxEigenvalue A := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg, show -(c • A) = c • (-A) by module,
    minEigenvalue_smul_of_nonneg (-A) hc, maxEigenvalue_eq_neg_minEigenvalue_neg]
  ring

/-- The largest eigenvalue of `0` is `0`. -/
@[simp, grind =]
theorem maxEigenvalue_zero : maxEigenvalue (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [maxEigenvalue_eq_neg_minEigenvalue_neg]

/-- The largest eigenvalue of `1` is `1`. -/
@[simp, grind =]
theorem maxEigenvalue_one : maxEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := maxEigenvalue_add_smul_one (0 : Matrix (Fin d) (Fin d) ℝ) 1
  simpa using h

/-- The largest eigenvalue of a real diagonal matrix is the supremum of its diagonal entries. -/
@[simp, grind =]
theorem maxEigenvalue_diagonal (lam : Fin d → ℝ) :
    maxEigenvalue (Matrix.diagonal lam) =
      Finset.sup' Finset.univ Finset.univ_nonempty lam := by
  apply le_antisymm
  · obtain ⟨v, hv, hveq⟩ := exists_unit_dotProduct_eq_maxEigenvalue (Matrix.diagonal lam)
    rw [← hveq]
    have hquad : v ⬝ᵥ (Matrix.diagonal lam *ᵥ v) = ∑ i, lam i * (v i * v i) := by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad]
    have hle_sup : ∑ i, lam i * (v i * v i) ≤
        ∑ i, Finset.sup' Finset.univ Finset.univ_nonempty lam * (v i * v i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' lam (Finset.mem_univ i)) (mul_self_nonneg (v i))
    have hsup_eq : ∑ i, Finset.sup' Finset.univ Finset.univ_nonempty lam * (v i * v i) =
        Finset.sup' Finset.univ Finset.univ_nonempty lam := by
      rw [← Finset.mul_sum]
      change Finset.sup' Finset.univ Finset.univ_nonempty lam * (v ⬝ᵥ v) = _
      rw [hv, mul_one]
    exact hsup_eq ▸ hle_sup
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hv : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
    simpa using dotProduct_le_maxEigenvalue (Matrix.diagonal lam) hv

/-- Orthogonal conjugation invariance: if `Qᵀ * Q = 1`, then
`maxEigenvalue (Qᵀ * A * Q) = maxEigenvalue A`. -/
theorem maxEigenvalue_conj_orthogonal (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) :
    maxEigenvalue (Qᵀ * A * Q) = maxEigenvalue A := by
  rw [maxEigenvalue_eq_neg_minEigenvalue_neg,
    show -(Qᵀ * A * Q) = Qᵀ * (-A) * Q by simp,
    minEigenvalue_conj_orthogonal (-A) Q hQ, ← maxEigenvalue_eq_neg_minEigenvalue_neg]

end NonzeroDim

private lemma maxEigenvalue_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    maxEigenvalue A = 0 := by
  have hempty :
      (Set.range fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦ v.1 ⬝ᵥ (A *ᵥ v.1)) = ∅ := by
    ext r
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro ⟨v, hv⟩
    simp [dotProduct] at hv
  rw [maxEigenvalue_def, hempty, Real.sSup_empty]

/-- Entrywise Lipschitz bound for `Matrix.maxEigenvalue`:
`|maxEigenvalue A - maxEigenvalue B| ≤ ∑ i, ∑ j, |A i j - B i j|`. -/
theorem abs_maxEigenvalue_sub_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    |maxEigenvalue A - maxEigenvalue B| ≤ ∑ i, ∑ j, |A i j - B i j| := by
  by_cases hd : d = 0
  · subst hd
    simp [maxEigenvalue_fin_zero]
  · have : NeZero d := ⟨hd⟩
    rw [maxEigenvalue_eq_neg_minEigenvalue_neg, maxEigenvalue_eq_neg_minEigenvalue_neg]
    have h := abs_minEigenvalue_sub_le (-A) (-B)
    have hsub : |-minEigenvalue (-A) - -minEigenvalue (-B)| =
        |minEigenvalue (-A) - minEigenvalue (-B)| := by
      rw [show -minEigenvalue (-A) - -minEigenvalue (-B) =
        -(minEigenvalue (-A) - minEigenvalue (-B)) by ring, abs_neg]
    have hsum : (∑ i, ∑ j, |(-A) i j - (-B) i j|) = ∑ i, ∑ j, |A i j - B i j| := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.neg_apply, Matrix.neg_apply, show -A i j - -B i j = -(A i j - B i j) by ring,
        abs_neg]
    linarith

/-- Continuity of `Matrix.maxEigenvalue` as a function on `Matrix (Fin d) (Fin d) ℝ`. -/
@[fun_prop]
theorem continuous_maxEigenvalue : Continuous (maxEigenvalue (d := d)) := by
  by_cases hd : d = 0
  · subst hd
    have hfun : (maxEigenvalue (d := 0)) = fun _ ↦ (0 : ℝ) := by
      ext A
      exact maxEigenvalue_fin_zero A
    rw [hfun]
    exact continuous_const
  · have : NeZero d := ⟨hd⟩
    have hfun : (maxEigenvalue (d := d)) = fun A ↦ -minEigenvalue (-A) := by
      ext A
      exact maxEigenvalue_eq_neg_minEigenvalue_neg A
    rw [hfun]
    exact (continuous_minEigenvalue.comp continuous_neg).neg

/-- Subadditivity of `Matrix.maxEigenvalue` on arbitrary finite square real matrices. -/
theorem maxEigenvalue_add_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    maxEigenvalue (A + B) ≤ maxEigenvalue A + maxEigenvalue B := by
  by_cases hd : d = 0
  · subst hd
    simp [maxEigenvalue_fin_zero]
  · have : NeZero d := ⟨hd⟩
    obtain ⟨v, hv, hveq⟩ := exists_unit_dotProduct_eq_maxEigenvalue (A + B)
    rw [← hveq, add_mulVec, dotProduct_add]
    exact add_le_add (dotProduct_le_maxEigenvalue A hv) (dotProduct_le_maxEigenvalue B hv)

/-- Superadditivity of `Matrix.minEigenvalue` on arbitrary finite square real matrices. -/
theorem le_minEigenvalue_add (A B : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue A + minEigenvalue B ≤ minEigenvalue (A + B) := by
  have h := maxEigenvalue_add_le (-A) (-B)
  rw [show -A + -B = -(A + B) by module] at h
  simp only [maxEigenvalue_neg] at h
  linarith

/-- Global convexity of `Matrix.maxEigenvalue` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem convexOn_maxEigenvalue : ConvexOn ℝ Set.univ (maxEigenvalue (d := d)) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hd : d = 0
  · subst hd
    simp [maxEigenvalue_fin_zero]
  · have : NeZero d := ⟨hd⟩
    calc maxEigenvalue (a • A + b • B)
        ≤ maxEigenvalue (a • A) + maxEigenvalue (b • B) := maxEigenvalue_add_le _ _
      _ = a * maxEigenvalue A + b * maxEigenvalue B := by
            rw [maxEigenvalue_smul_of_nonneg A ha, maxEigenvalue_smul_of_nonneg B hb]

/-- Global concavity of `Matrix.minEigenvalue` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem concaveOn_minEigenvalue : ConcaveOn ℝ Set.univ (minEigenvalue (d := d)) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  have h := convexOn_maxEigenvalue.2 (Set.mem_univ (-A)) (Set.mem_univ (-B)) ha hb hab
  simp only [smul_neg, ← neg_add, maxEigenvalue_neg, smul_eq_mul] at h ⊢
  linarith

/-- Global convexity of `fun A ↦ -minEigenvalue A` on `Matrix (Fin d) (Fin d) ℝ`. -/
theorem convexOn_neg_minEigenvalue :
    ConvexOn ℝ Set.univ (fun A : Matrix (Fin d) (Fin d) ℝ ↦ -minEigenvalue A) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  have h := concaveOn_minEigenvalue.2 (Set.mem_univ A) (Set.mem_univ B) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

end MaxEigenvalue

/-! ### Rank-One Subdifferentials on the Symmetric Matrix Subspace -/

section SymmetricSubdifferential

variable {d : ℕ}

/-- Cyclicity identity for the rank-one outer product `symmVecMulVec w`:
`trace ((symmVecMulVec w) * B) = w ⬝ᵥ (B *ᵥ w)` for any matrix `B : Matrix (Fin d) (Fin d) ℝ`. -/
theorem trace_symmVecMulVec_mul (w : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    (((symmVecMulVec w : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) * B).trace = w ⬝ᵥ (B *ᵥ w) := by
  rw [coe_symmVecMulVec, Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

/-- Left Frobenius inner product with `symmVecMulVec w` equals the Rayleigh quadratic form
`w ⬝ᵥ (A *ᵥ w)`. -/
@[grind =]
theorem inner_symmVecMulVec_left (w : Fin d → ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    ⟪symmVecMulVec w, A⟫ = w ⬝ᵥ ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ w) := by
  rw [real_inner_comm, selfAdjoint.inner_eq_trace_mul, trace_symmVecMulVec_mul]

/-- Frobenius inner product with `symmVecMulVec w` on the right equals the Rayleigh quadratic form
`w ⬝ᵥ (A *ᵥ w)`. -/
@[grind =]
theorem inner_symmVecMulVec_right
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (w : Fin d → ℝ) :
    ⟪A, symmVecMulVec w⟫ = w ⬝ᵥ ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ w) := by
  rw [selfAdjoint.inner_eq_trace_mul, trace_symmVecMulVec_mul]

/-- Global convexity of `maxEigenvalue` on `selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)`. -/
theorem convexOn_maxEigenvalue_selfAdjoint :
    ConvexOn ℝ Set.univ (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)) :=
  convexOn_maxEigenvalue.comp_linearMap (Submodule.subtype _)

/-- Global concavity of `minEigenvalue` on `selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)`. -/
theorem concaveOn_minEigenvalue_selfAdjoint :
    ConcaveOn ℝ Set.univ (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      minEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)) :=
  concaveOn_minEigenvalue.comp_linearMap (Submodule.subtype _)

/-- Global convexity of `-minEigenvalue` on
`selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)`. -/
theorem convexOn_neg_minEigenvalue_selfAdjoint :
    ConvexOn ℝ Set.univ (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      -minEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)) :=
  convexOn_neg_minEigenvalue.comp_linearMap (Submodule.subtype _)

/-- **Rank-one subgradient of `λ_max`**: any unit vector `w` attaining
`w ⬝ᵥ (A *ᵥ w) = maxEigenvalue A` gives `symmVecMulVec w ∈ ∂(λ_max)(A)` on the symmetric matrix
subspace. -/
theorem symmVecMulVec_mem_subdifferential_maxEigenvalue
    {A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)} {w : Fin d → ℝ}
    (hw_unit : w ⬝ᵥ w = 1)
    (hw_eq : w ⬝ᵥ ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ w) =
      maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)) :
    symmVecMulVec w ∈ TauCeti.subdifferential
      (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
      (fun M : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (maxEigenvalue (M : Matrix (Fin d) (Fin d) ℝ) : EReal)) A := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro B
  rw [innerₗ_apply_apply, inner_symmVecMulVec_right, Submodule.coe_sub, sub_mulVec, dotProduct_sub,
    hw_eq]
  have hle := dotProduct_le_maxEigenvalue (B : Matrix (Fin d) (Fin d) ℝ) hw_unit
  linarith

/-- Eigenvector form of `Matrix.symmVecMulVec_mem_subdifferential_maxEigenvalue`: if `w` is a unit
leading eigenvector `(A : Matrix (Fin d) (Fin d) ℝ) *ᵥ w = maxEigenvalue A • w`, then
`symmVecMulVec w ∈ ∂(λ_max)(A)`. -/
theorem symmVecMulVec_mem_subdifferential_maxEigenvalue_of_mulVec
    {A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)} {w : Fin d → ℝ}
    (hw_unit : w ⬝ᵥ w = 1)
    (hw_eig : (A : Matrix (Fin d) (Fin d) ℝ) *ᵥ w =
      maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ) • w) :
    symmVecMulVec w ∈ TauCeti.subdifferential
      (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
      (fun M : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (maxEigenvalue (M : Matrix (Fin d) (Fin d) ℝ) : EReal)) A :=
  symmVecMulVec_mem_subdifferential_maxEigenvalue hw_unit (by
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_unit, mul_one])

/-- **Rank-one subgradient of `-λ_min`**: any unit vector `u` attaining
`u ⬝ᵥ (A *ᵥ u) = minEigenvalue A` gives `-symmVecMulVec u ∈ ∂(-λ_min)(A)` on the symmetric matrix
subspace. -/
theorem neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue
    {A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)} {u : Fin d → ℝ}
    (hu_unit : u ⬝ᵥ u = 1)
    (hu_eq : u ⬝ᵥ ((A : Matrix (Fin d) (Fin d) ℝ) *ᵥ u) =
      minEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)) :
    -symmVecMulVec u ∈ TauCeti.subdifferential
      (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
      (fun M : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (((-minEigenvalue (M : Matrix (Fin d) (Fin d) ℝ)) : ℝ) : EReal)) A := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro B
  rw [innerₗ_apply_apply, inner_neg_right, inner_symmVecMulVec_right, Submodule.coe_sub,
    sub_mulVec, dotProduct_sub, hu_eq]
  have hle := minEigenvalue_le_dotProduct (B : Matrix (Fin d) (Fin d) ℝ) hu_unit
  linarith

/-- Eigenvector form of `Matrix.neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue`: if `u` is
a unit eigenvector for `minEigenvalue A`, then `-symmVecMulVec u ∈ ∂(-λ_min)(A)`. -/
theorem neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_of_mulVec
    {A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)} {u : Fin d → ℝ}
    (hu_unit : u ⬝ᵥ u = 1)
    (hu_eig : (A : Matrix (Fin d) (Fin d) ℝ) *ᵥ u =
      minEigenvalue (A : Matrix (Fin d) (Fin d) ℝ) • u) :
    -symmVecMulVec u ∈ TauCeti.subdifferential
      (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
      (fun M : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (((-minEigenvalue (M : Matrix (Fin d) (Fin d) ℝ)) : ℝ) : EReal)) A :=
  neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue hu_unit (by
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_unit, mul_one])

/-- In nonzero dimension, `∂(λ_max)(A)` is nonempty at every symmetric matrix `A`. -/
theorem nonempty_subdifferential_maxEigenvalue [NeZero d]
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    (TauCeti.subdifferential
      (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
      (fun M : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (maxEigenvalue (M : Matrix (Fin d) (Fin d) ℝ) : EReal)) A).Nonempty := by
  obtain ⟨w, hw, hweq⟩ :=
    exists_unit_dotProduct_eq_maxEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)
  exact ⟨symmVecMulVec w, symmVecMulVec_mem_subdifferential_maxEigenvalue hw hweq⟩

/-- In nonzero dimension, `∂(-λ_min)(A)` is nonempty at every symmetric matrix `A`. -/
theorem nonempty_subdifferential_neg_minEigenvalue [NeZero d]
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    (TauCeti.subdifferential
      (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
      (fun M : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (((-minEigenvalue (M : Matrix (Fin d) (Fin d) ℝ)) : ℝ) : EReal)) A).Nonempty := by
  obtain ⟨u, hu, hueq⟩ :=
    exists_unit_dotProduct_eq_minEigenvalue (A : Matrix (Fin d) (Fin d) ℝ)
  exact ⟨-symmVecMulVec u, neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue hu hueq⟩

end SymmetricSubdifferential

/-! ### Symmetric Affine Matrix Pencils and Pullback Subdifferentials -/

section AffinePencil

variable {κ : Type*} [Fintype κ] {d : ℕ}

/-- Symmetric affine matrix pencil `z ↦ A₀ + ∑ j, z j • B j` on `EuclideanSpace ℝ κ`. -/
noncomputable def symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (z : EuclideanSpace ℝ κ) :
    selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  A₀ + ∑ j : κ, z j • B j

/-- Definitional formula for `Matrix.symmAffinePencil`. -/
theorem symmAffinePencil_def
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (z : EuclideanSpace ℝ κ) :
    symmAffinePencil A₀ B z = A₀ + ∑ j : κ, z j • B j := by
  rw [symmAffinePencil]

/-- Ambient matrix coercion of `Matrix.symmAffinePencil`. -/
@[simp, grind =]
theorem coe_symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (z : EuclideanSpace ℝ κ) :
    ((symmAffinePencil A₀ B z : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) =
      (A₀ : Matrix (Fin d) (Fin d) ℝ) +
        ∑ j : κ, z j • (B j : Matrix (Fin d) (Fin d) ℝ) := by
  rw [symmAffinePencil_def, Submodule.coe_add]
  congr 1
  exact (map_sum (Submodule.subtype _) (fun j : κ ↦ z j • B j) Finset.univ).trans
    (Finset.sum_congr rfl fun _ _ ↦ rfl)

private lemma symmAffinePencil_sub
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (z' z : EuclideanSpace ℝ κ) :
    symmAffinePencil A₀ B z' - symmAffinePencil A₀ B z = ∑ j : κ, (z' j - z j) • B j := by
  rw [symmAffinePencil_def, symmAffinePencil_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_smul]

private lemma symmAffinePencil_affine_combo
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (z₁ z₂ : EuclideanSpace ℝ κ) {a b : ℝ} (hab : a + b = 1) :
    symmAffinePencil A₀ B (a • z₁ + b • z₂) =
      a • symmAffinePencil A₀ B z₁ + b • symmAffinePencil A₀ B z₂ := by
  rw [symmAffinePencil_def, symmAffinePencil_def, symmAffinePencil_def, smul_add, smul_add,
    add_add_add_comm, ← add_smul, hab, one_smul, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, smul_smul]

/-- **Pullback subgradient rule along a symmetric affine matrix pencil**: if
`G ∈ ∂ψ(symmAffinePencil A₀ B z)`, then the trace-pairing vector `j ↦ trace (G * B j)` belongs to
`∂(ψ ∘ symmAffinePencil A₀ B)(z)` on `EuclideanSpace ℝ κ`. -/
theorem mem_subdifferential_symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (ψ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) → EReal)
    {z : EuclideanSpace ℝ κ}
    {G : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hG : G ∈ TauCeti.subdifferential
      (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
      ψ (symmAffinePencil A₀ B z)) :
    WithLp.toLp 2 (fun j : κ ↦
      ((G : Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ κ))
        (fun w : EuclideanSpace ℝ κ ↦ ψ (symmAffinePencil A₀ B w)) z := by
  obtain ⟨hbot, htop, hineq⟩ := (TauCeti.mem_subdifferential_iff _).mp hG
  refine (TauCeti.mem_subdifferential_iff _).mpr ⟨hbot, htop, fun z' ↦ ?_⟩
  have hinner : innerₗ (EuclideanSpace ℝ κ) (z' - z) (WithLp.toLp 2 fun j : κ ↦
        ((G : Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace) =
      innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
        (symmAffinePencil A₀ B z' - symmAffinePencil A₀ B z) G := by
    rw [innerₗ_apply_apply, innerₗ_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      symmAffinePencil_sub, sum_inner]
    simp only [dotProduct, PiLp.sub_apply, star_trivial, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [selfAdjoint.inner_eq_trace_mul]
    ring
  rw [hinner]
  exact hineq (symmAffinePencil A₀ B z')

/-- Convexity of `z ↦ maxEigenvalue (symmAffinePencil A₀ B z)` on `EuclideanSpace ℝ κ`. -/
theorem convexOn_maxEigenvalue_symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ κ ↦
      maxEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [symmAffinePencil_affine_combo A₀ B z₁ z₂ hab]
  exact convexOn_maxEigenvalue_selfAdjoint.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Concavity of `z ↦ minEigenvalue (symmAffinePencil A₀ B z)` on `EuclideanSpace ℝ κ`. -/
theorem concaveOn_minEigenvalue_symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    ConcaveOn ℝ Set.univ (fun z : EuclideanSpace ℝ κ ↦
      minEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [symmAffinePencil_affine_combo A₀ B z₁ z₂ hab]
  exact concaveOn_minEigenvalue_selfAdjoint.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Convexity of `z ↦ -minEigenvalue (symmAffinePencil A₀ B z)` on `EuclideanSpace ℝ κ`. -/
theorem convexOn_neg_minEigenvalue_symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ κ ↦
      -minEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have h := (concaveOn_minEigenvalue_symmAffinePencil A₀ B).2 (Set.mem_univ z₁) (Set.mem_univ z₂)
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- **Rank-one pullback subgradient of `λ_max ∘ symmAffinePencil`**: any unit vector `w` attaining
`maxEigenvalue (symmAffinePencil A₀ B z)` gives
`toLp 2 (fun j ↦ trace (symmVecMulVec w * B j)) ∈ ∂(λ_max ∘ symmAffinePencil A₀ B)(z)`. -/
theorem symmVecMulVec_mem_subdifferential_maxEigenvalue_symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    {z : EuclideanSpace ℝ κ} {w : Fin d → ℝ} (hw_unit : w ⬝ᵥ w = 1)
    (hw_eq : w ⬝ᵥ (((symmAffinePencil A₀ B z :
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *ᵥ w) =
      maxEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)) :
    WithLp.toLp 2 (fun j : κ ↦
      (((symmVecMulVec w : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ κ))
        (fun y : EuclideanSpace ℝ κ ↦
          (maxEigenvalue ((symmAffinePencil A₀ B y :
            selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
              Matrix (Fin d) (Fin d) ℝ) : EReal)) z :=
  mem_subdifferential_symmAffinePencil A₀ B _
    (symmVecMulVec_mem_subdifferential_maxEigenvalue hw_unit hw_eq)

/-- Eigenvector form of
`Matrix.symmVecMulVec_mem_subdifferential_maxEigenvalue_symmAffinePencil`. -/
theorem symmVecMulVec_mem_subdifferential_maxEigenvalue_symmAffinePencil_of_mulVec
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    {z : EuclideanSpace ℝ κ} {w : Fin d → ℝ} (hw_unit : w ⬝ᵥ w = 1)
    (hw_eig : ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *ᵥ w =
      maxEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
          Matrix (Fin d) (Fin d) ℝ) • w) :
    WithLp.toLp 2 (fun j : κ ↦
      (((symmVecMulVec w : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ κ))
        (fun y : EuclideanSpace ℝ κ ↦
          (maxEigenvalue ((symmAffinePencil A₀ B y :
            selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
              Matrix (Fin d) (Fin d) ℝ) : EReal)) z :=
  mem_subdifferential_symmAffinePencil A₀ B _
    (symmVecMulVec_mem_subdifferential_maxEigenvalue_of_mulVec hw_unit hw_eig)

/-- **Rank-one pullback subgradient of `-λ_min ∘ symmAffinePencil`**: any unit vector `u` attaining
`minEigenvalue (symmAffinePencil A₀ B z)` gives
`toLp 2 (fun j ↦ -trace (symmVecMulVec u * B j)) ∈ ∂(-λ_min ∘ symmAffinePencil A₀ B)(z)`. -/
theorem neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_symmAffinePencil
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    {z : EuclideanSpace ℝ κ} {u : Fin d → ℝ} (hu_unit : u ⬝ᵥ u = 1)
    (hu_eq : u ⬝ᵥ (((symmAffinePencil A₀ B z :
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *ᵥ u) =
      minEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)) :
    WithLp.toLp 2 (fun j : κ ↦
      -(((symmVecMulVec u : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ κ))
        (fun y : EuclideanSpace ℝ κ ↦
          (((-minEigenvalue ((symmAffinePencil A₀ B y :
            selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
              Matrix (Fin d) (Fin d) ℝ)) : ℝ) : EReal)) z := by
  have hsub := mem_subdifferential_symmAffinePencil A₀ B _
    (neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue hu_unit hu_eq)
  have hvec : WithLp.toLp 2 (fun j : κ ↦
      ((((-symmVecMulVec u : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace)) =
      WithLp.toLp 2 (fun j : κ ↦
        -(((symmVecMulVec u : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
          Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace) := by
    ext j
    simp only [Submodule.coe_neg, neg_mul, trace_neg]
  exact hvec ▸ hsub

/-- Eigenvector form of
`Matrix.neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_symmAffinePencil`. -/
theorem neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_symmAffinePencil_of_mulVec
    (A₀ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (B : κ → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    {z : EuclideanSpace ℝ κ} {u : Fin d → ℝ} (hu_unit : u ⬝ᵥ u = 1)
    (hu_eig : ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *ᵥ u =
      minEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
          Matrix (Fin d) (Fin d) ℝ) • u) :
    WithLp.toLp 2 (fun j : κ ↦
      -(((symmVecMulVec u : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) * (B j : Matrix (Fin d) (Fin d) ℝ)).trace) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ κ))
        (fun y : EuclideanSpace ℝ κ ↦
          (((-minEigenvalue ((symmAffinePencil A₀ B y :
            selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
              Matrix (Fin d) (Fin d) ℝ)) : ℝ) : EReal)) z :=
  neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_symmAffinePencil A₀ B hu_unit (by
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_unit, mul_one])

end AffinePencil

/-! ### Dimension-Two Attainment and Sharpness Witnesses -/

section Witnesses

private noncomputable def twoByTwoCoupled :
    selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨Matrix.of fun i j ↦ if i = j then 2 else 1,
    Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
      rw [Matrix.isHermitian_iff_isSymm, IsSymm.ext_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp⟩

private lemma twoByTwoCoupled_quad (v : Fin 2 → ℝ) :
    v ⬝ᵥ ((twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, twoByTwoCoupled, Matrix.of_apply]
  norm_num
  ring

private lemma twoByTwoCoupled_maxEigenvalue :
    maxEigenvalue (twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ) = 3 := by
  let w : Fin 2 → ℝ := fun _ ↦ (√2)⁻¹
  have hw_unit : w ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Fin.sum_univ_two]
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw_quad : w ⬝ᵥ ((twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w) = 3 := by
    rw [twoByTwoCoupled_quad]
    simp only [w]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
  refine le_antisymm ?_ (hw_quad ▸ dotProduct_le_maxEigenvalue _ hw_unit)
  obtain ⟨v, hv, hveq⟩ :=
    exists_unit_dotProduct_eq_maxEigenvalue (twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ)
  rw [← hveq, twoByTwoCoupled_quad]
  have hnorm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hv
  have hsq : (v 0 + v 1) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [sq_nonneg (v 0 - v 1)]
  linarith

private lemma twoByTwoCoupled_minEigenvalue :
    minEigenvalue (twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then (√2)⁻¹ else -(√2)⁻¹
  have hu_unit : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Fin.sum_univ_two]
    norm_num
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu_quad : u ⬝ᵥ ((twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) = 1 := by
    rw [twoByTwoCoupled_quad]
    simp only [u]
    norm_num
  refine le_antisymm (hu_quad ▸ minEigenvalue_le_dotProduct _ hu_unit) ?_
  obtain ⟨v, hv, hveq⟩ :=
    exists_unit_dotProduct_eq_minEigenvalue (twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ)
  rw [← hveq, twoByTwoCoupled_quad]
  have hnorm : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hv
  nlinarith [sq_nonneg (v 0 + v 1)]

/-- **Non-diagonal `Fin 2` attainment witness**: on `A = [[2, 1], [1, 2]]`,
`λ_max(A) = 3`, `λ_min(A) = 1`, `w wᵀ ∈ ∂λ_max(A)`, and `-u uᵀ ∈ ∂(-λ_min)(A)` for the unit
eigenvectors `w = (1/√2, 1/√2)` and `u = (1/√2, -1/√2)`. -/
theorem eigenSubdiff_witness_fin_two :
    let A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨Matrix.of fun i j ↦ if i = j then 2 else 1,
        Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
          rw [Matrix.isHermitian_iff_isSymm, IsSymm.ext_iff]
          intro i j
          fin_cases i <;> fin_cases j <;> simp⟩
    let w : Fin 2 → ℝ := fun _ ↦ (√2)⁻¹
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then (√2)⁻¹ else -(√2)⁻¹
    maxEigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) = 3 ∧
      minEigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      symmVecMulVec w ∈ TauCeti.subdifferential
        (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
        (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          (maxEigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ) : EReal)) A ∧
      -symmVecMulVec u ∈ TauCeti.subdifferential
        (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
        (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          (((-minEigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ)) : ℝ) : EReal)) A := by
  intro A w u
  have hA : A = twoByTwoCoupled := rfl
  have hw_unit : w ⬝ᵥ w = 1 := by
    simp only [w, dotProduct, Fin.sum_univ_two]
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu_unit : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Fin.sum_univ_two]
    norm_num
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw_eig : (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w =
      maxEigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) • w := by
    rw [hA, twoByTwoCoupled_maxEigenvalue]
    ext i
    fin_cases i <;>
      simp only [twoByTwoCoupled, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, w] <;> norm_num <;> ring
  have hu_eig : (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u =
      minEigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) • u := by
    rw [hA, twoByTwoCoupled_minEigenvalue]
    ext i
    fin_cases i <;>
      simp only [twoByTwoCoupled, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, u] <;> norm_num <;> ring
  rw [hA]
  exact ⟨twoByTwoCoupled_maxEigenvalue, twoByTwoCoupled_minEigenvalue,
    symmVecMulVec_mem_subdifferential_maxEigenvalue_of_mulVec hw_unit hw_eig,
    neg_symmVecMulVec_mem_subdifferential_neg_minEigenvalue_of_mulVec hu_unit hu_eig⟩

/-- **Affine pencil `Fin 2` witness**: on `P(z) = I₂ + z₀ e₀ e₀ᵀ + z₁ e₁ e₁ᵀ` at `z = (2, 1)`,
`λ_max(P(z)) = 3` and `(1, 0) ∈ ∂(λ_max ∘ P)(z)`. -/
theorem eigenSubdiff_pencil_witness_fin_two :
    let A₀ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.1 isHermitian_one⟩
    let B : Fin 2 → selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      fun j ↦ symmVecMulVec (Pi.single j (1 : ℝ))
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    maxEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 3 ∧
      WithLp.toLp 2 ![1, 0] ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (maxEigenvalue ((symmAffinePencil A₀ B y :
            selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
              Matrix (Fin 2) (Fin 2) ℝ) : EReal)) z := by
  intro A₀ B z
  have hdiag : ((symmAffinePencil A₀ B z :
      selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₀, B, z, Fin.sum_univ_two] <;> norm_num
  have hmax : maxEigenvalue ((symmAffinePencil A₀ B z :
      selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 3 := by
    rw [hdiag, maxEigenvalue_diagonal]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · have h0 := Finset.le_sup' (fun i : Fin 2 ↦ (![3, 2] : Fin 2 → ℝ) i) (Finset.mem_univ 0)
      simp at h0 ⊢
  have hw_unit : (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hw_eq : (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ
      (((symmAffinePencil A₀ B z : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single 0 1) =
      maxEigenvalue ((symmAffinePencil A₀ B z :
        selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hmax, hdiag]
    simp [dotProduct, mulVec_diagonal]
  have hsub := symmVecMulVec_mem_subdifferential_maxEigenvalue_symmAffinePencil A₀ B hw_unit hw_eq
  have hvec : WithLp.toLp 2 (fun j : Fin 2 ↦
      (((symmVecMulVec (Pi.single 0 1) : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) * (B j : Matrix (Fin 2) (Fin 2) ℝ)).trace) =
      WithLp.toLp 2 ![1, 0] := by
    ext j
    fin_cases j
    · simp [B, trace_symmVecMulVec_mul]
    · simp [B, trace_symmVecMulVec_mul, Matrix.mulVec_single]
  refine ⟨hmax, hvec ▸ hsub⟩

/-- **Unit-norm sharpness counterexample**: on `A = [[2, 1], [1, 2]]`, the unnormalized leading
eigenvector `v = (1, 1)` satisfies `A *ᵥ v = 3 • v` and `v ⬝ᵥ v = 2 ≠ 1`, and `v vᵀ ∉ ∂λ_max(A)`. -/
theorem not_symmVecMulVec_mem_subdifferential_maxEigenvalue_unnormalized :
    let A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨Matrix.of fun i j ↦ if i = j then 2 else 1,
        Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
          rw [Matrix.isHermitian_iff_isSymm, IsSymm.ext_iff]
          intro i j
          fin_cases i <;> fin_cases j <;> simp⟩
    let v : Fin 2 → ℝ := ![1, 1]
    (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = 3 • v ∧
      v ⬝ᵥ v = 2 ∧
      symmVecMulVec v ∉ TauCeti.subdifferential
        (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
        (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          (maxEigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ) : EReal)) A := by
  intro A v
  have hA : A = twoByTwoCoupled := rfl
  have heig : (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = 3 • v := by
    rw [hA]
    ext i
    fin_cases i <;>
      simp [twoByTwoCoupled, v, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hv2 : v ⬝ᵥ v = 2 := by
    simp [v, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨heig, hv2, fun hmem ↦ ?_⟩
  rw [hA] at hmem
  have hineq := (TauCeti.mem_subdifferential_coe_iff _ _).mp hmem ((2 : ℝ) • twoByTwoCoupled)
  rw [innerₗ_apply_apply,
    show (2 : ℝ) • twoByTwoCoupled - twoByTwoCoupled = twoByTwoCoupled by module,
    inner_symmVecMulVec_right, Submodule.coe_smul,
    twoByTwoCoupled_maxEigenvalue, maxEigenvalue_smul_of_nonneg _ (by norm_num),
    twoByTwoCoupled_maxEigenvalue, twoByTwoCoupled_quad] at hineq
  have hvquad : (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 = 6 := by
    simp [v]; norm_num
  linarith

/-- **Leading-eigenvector sharpness counterexample**: on `A = [[2, 1], [1, 2]]`, the unit
minimal eigenvector `u = (1/√2, -1/√2)` satisfies `u uᵀ ∉ ∂λ_max(A)`. -/
theorem not_symmVecMulVec_mem_subdifferential_maxEigenvalue_of_minVec :
    let A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨Matrix.of fun i j ↦ if i = j then 2 else 1,
        Matrix.isHermitian_iff_isSelfAdjoint.1 <| by
          rw [Matrix.isHermitian_iff_isSymm, IsSymm.ext_iff]
          intro i j
          fin_cases i <;> fin_cases j <;> simp⟩
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then (√2)⁻¹ else -(√2)⁻¹
    u ⬝ᵥ u = 1 ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u = 1 • u ∧
      symmVecMulVec u ∉ TauCeti.subdifferential
        (innerₗ (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
        (fun M : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          (maxEigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ) : EReal)) A := by
  intro A u
  have hA : A = twoByTwoCoupled := rfl
  have hu_unit : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Fin.sum_univ_two]
    norm_num
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu_eig : (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u = 1 • u := by
    rw [hA]
    ext i
    fin_cases i <;>
      simp [twoByTwoCoupled, u, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨hu_unit, hu_eig, fun hmem ↦ ?_⟩
  rw [hA] at hmem
  have hineq := (TauCeti.mem_subdifferential_coe_iff _ _).mp hmem 0
  rw [innerₗ_apply_apply, zero_sub, inner_neg_left, inner_symmVecMulVec_right,
    Submodule.coe_zero, maxEigenvalue_zero, twoByTwoCoupled_maxEigenvalue] at hineq
  have hquad : u ⬝ᵥ ((twoByTwoCoupled : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u) = 1 := by
    rw [← hA, hu_eig, one_smul, hu_unit]
  linarith

end Witnesses

end Matrix
