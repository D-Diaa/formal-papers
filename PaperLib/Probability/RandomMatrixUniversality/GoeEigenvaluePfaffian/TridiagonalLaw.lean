module

public import PaperLib.Probability.RandomMatrixUniversality.GueTridiagonalLaw

import PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder

/-!
# Dumitriu--Edelman Tridiagonal Law for the Real Symmetric GOE

This module proves that the eigenvalues of the `N × N` Gaussian Orthogonal Ensemble
(`TauCeti.Probability.gaussianEnsemble 1 N` under `ProbabilityTheory.gaussianMatrixMeasure N`)
have the exact same joint distribution as `(√N)⁻¹` times the eigenvalues of the real symmetric
tridiagonal Dumitriu--Edelman matrix `T_N(a, b)` with independent `N(0, 2)` diagonal entries and
independent `χ_{N - 1 - j}` subdiagonal entries.

## Main declarations

* `ProbabilityTheory.unscaledGoeMatrixReal`, `ProbabilityTheory.unscaledGoeMatrix`,
  `ProbabilityTheory.unscaledGoeMatrix_eq_map_real`,
  `ProbabilityTheory.gaussianEnsemble_one_eq_smul_unscaled`: unscaled `N × N` real symmetric GOE
  matrix `√N · GOE_N` over `ℝ` and `ℂ` and its relation to `TauCeti.Probability.gaussianEnsemble`.
* `ProbabilityTheory.map_unscaledGoeMatrixReal_conj_orthogonal`,
  `ProbabilityTheory.star_map_ofReal_matrix`,
  `ProbabilityTheory.map_unscaledGoeMatrix_conj_orthogonal`: orthogonal conjugation invariance of
  the unscaled GOE under `ProbabilityTheory.gaussianMatrixMeasure N`.
* `ProbabilityTheory.goeTridiagMeasure`, `ProbabilityTheory.isProbabilityMeasure_goeTridiagMeasure`:
  product probability law of independent `N(0, 2)` diagonals and `χ_{N - 1 - j}` subdiagonals.
* `ProbabilityTheory.map_eigenvalues₀_unscaledGoeMatrix_eq_tridiag` and
  `ProbabilityTheory.map_eigenvalues₀_gaussianEnsemble_one_eq_tridiag`: equality of joint ordered
  eigenvalue distributions between GOE and the Dumitriu--Edelman `β = 1` tridiagonal ensemble.

## Source correspondence

Companion `β = 1` Dumitriu--Edelman tridiagonalization module to
`PaperLib.Probability.RandomMatrixUniversality.GueTridiagonalLaw`.
-/

public section
noncomputable section

open Complex MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Unscaled GOE matrices over `ℝ` and `ℂ` -/

/-- Unscaled `N × N` real symmetric GOE matrix: diagonal entries `√2 * g (i, i)` and off-diagonal
entries `g (min i j, max i j)`. -/
def unscaledGoeMatrixReal (N : ℕ) (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt 2 * g (i, i)
    else if i < j then g (i, j)
    else g (j, i)

/-- Definitional expansion of `ProbabilityTheory.unscaledGoeMatrixReal`. -/
theorem unscaledGoeMatrixReal_def (N : ℕ) (g : Fin N × Fin N → ℝ) :
    unscaledGoeMatrixReal N g =
      Matrix.of fun i j ↦
        if i = j then Real.sqrt 2 * g (i, i)
        else if i < j then g (i, j)
        else g (j, i) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.unscaledGoeMatrixReal`. -/
@[simp, grind =]
theorem unscaledGoeMatrixReal_apply (N : ℕ) (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    unscaledGoeMatrixReal N g i j =
      if i = j then Real.sqrt 2 * g (i, i)
      else if i < j then g (i, j)
      else g (j, i) := by rfl

/-- Unscaled `N × N` complex-embedded GOE matrix: diagonal entries `√2 * g (i, i)` and
off-diagonal entries `g (min i j, max i j)` cast to `ℂ`. -/
def unscaledGoeMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if i = j then ((Real.sqrt 2 * g (i, i) : ℝ) : ℂ)
    else if i < j then (g (i, j) : ℂ)
    else (g (j, i) : ℂ)

/-- Definitional expansion of `ProbabilityTheory.unscaledGoeMatrix`. -/
theorem unscaledGoeMatrix_def (N : ℕ) (g : Fin N × Fin N → ℝ) :
    unscaledGoeMatrix N g =
      Matrix.of fun i j ↦
        if i = j then ((Real.sqrt 2 * g (i, i) : ℝ) : ℂ)
        else if i < j then (g (i, j) : ℂ)
        else (g (j, i) : ℂ) := by rfl

/-- Entrywise evaluation of `ProbabilityTheory.unscaledGoeMatrix`. -/
@[simp, grind =]
theorem unscaledGoeMatrix_apply (N : ℕ) (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    unscaledGoeMatrix N g i j =
      if i = j then ((Real.sqrt 2 * g (i, i) : ℝ) : ℂ)
      else if i < j then (g (i, j) : ℂ)
      else (g (j, i) : ℂ) := by rfl

/-- `unscaledGoeMatrix N g` is the entrywise `Complex.ofReal` image of
`unscaledGoeMatrixReal N g`. -/
theorem unscaledGoeMatrix_eq_map_real (N : ℕ) (g : Fin N × Fin N → ℝ) :
    unscaledGoeMatrix N g = (unscaledGoeMatrixReal N g).map Complex.ofReal := by
  ext i j
  simp only [unscaledGoeMatrix_apply, map_apply, unscaledGoeMatrixReal_apply]
  split_ifs <;> rfl

/-- Every realization of `unscaledGoeMatrixReal` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_unscaledGoeMatrixReal (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (unscaledGoeMatrixReal N g).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, unscaledGoeMatrixReal_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.ne', h.not_gt]
  · simp
  · simp [h, h.ne, h.ne', h.not_gt]

/-- Every realization of `unscaledGoeMatrix` is Hermitian over `ℂ`. -/
theorem isHermitian_unscaledGoeMatrix (N : ℕ) (g : Fin N × Fin N → ℝ) :
    (unscaledGoeMatrix N g).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun (isHermitian_unscaledGoeMatrixReal N g) i) j
  rw [unscaledGoeMatrix_eq_map_real]
  simp only [conjTranspose_apply, map_apply, star_trivial, Complex.star_def,
    Complex.conj_ofReal] at h ⊢
  exact congrArg Complex.ofReal h

/-- `gaussianEnsemble 1 N g` equals `(√N)⁻¹ • unscaledGoeMatrix N g`. -/
theorem gaussianEnsemble_one_eq_smul_unscaled (N : ℕ) (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 1 N g = ((Real.sqrt N)⁻¹ : ℝ) • unscaledGoeMatrix N g := by
  ext i j
  simp only [gaussianEnsemble_apply, Matrix.smul_apply, unscaledGoeMatrix_apply,
    Complex.real_smul, Complex.ofReal_inv, ↓reduceIte]

/-- `unscaledGoeMatrixReal N` is continuous in the Gaussian coordinate array `g`. -/
theorem continuous_unscaledGoeMatrixReal (N : ℕ) : Continuous (unscaledGoeMatrixReal N) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [unscaledGoeMatrixReal_apply]
  split_ifs <;> fun_prop

/-- `unscaledGoeMatrix N` is continuous in the Gaussian coordinate array `g`. -/
theorem continuous_unscaledGoeMatrix (N : ℕ) : Continuous (unscaledGoeMatrix N) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [unscaledGoeMatrix_apply]
  split_ifs <;> fun_prop

/-! ### Orthogonal conjugation invariance of the unscaled GOE -/

/-- Upper-triangular index pairs `(i, j)` with `i ≤ j`. -/
private abbrev UpperIdx (N : ℕ) : Type := {p : Fin N × Fin N // p.1 ≤ p.2}

/-- Symmetric real `N × N` matrix built from upper-triangular Gaussian coordinates. -/
private def unscaledGoeFromUpper (N : ℕ) (u : UpperIdx N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then Real.sqrt 2 * u ⟨(i, i), le_rfl⟩
    else if hij : i < j then u ⟨(i, j), hij.le⟩
    else u ⟨(j, i), le_of_not_gt hij⟩

private lemma unscaledGoeMatrixReal_eq_fromUpper (N : ℕ) (g : Fin N × Fin N → ℝ) :
    unscaledGoeMatrixReal N g = unscaledGoeFromUpper N (fun u ↦ g u.1) := by
  ext i j
  simp only [unscaledGoeMatrixReal_apply, unscaledGoeFromUpper, of_apply]
  split_ifs <;> rfl

/-- Inverse coordinate map extracting upper-triangular coordinates from any `N × N` real matrix. -/
private def unscaledGoeUpperCoord (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : UpperIdx N → ℝ :=
  fun u ↦ if u.1.1 = u.1.2 then A u.1.1 u.1.1 / Real.sqrt 2 else A u.1.1 u.1.2

private lemma isHermitian_unscaledGoeFromUpper (N : ℕ) (u : UpperIdx N → ℝ) :
    (unscaledGoeFromUpper N u).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, unscaledGoeFromUpper, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.ne', h.not_gt]
  · simp
  · simp [h, h.ne, h.ne', h.not_gt]

private lemma unscaledGoeFromUpper_upperCoord {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    unscaledGoeFromUpper N (unscaledGoeUpperCoord N A) = A := by
  ext i j
  simp only [unscaledGoeFromUpper, unscaledGoeUpperCoord, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne]
  · simp only [↓reduceIte]
    have hs2ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2ne]
  · simp only [h.ne', ↓reduceIte, h.not_gt, h.ne]
    have hsym := congr_fun (congr_fun hA i) j
    simpa [conjTranspose_apply] using hsym

private lemma trace_mul_unscaledGoeFromUpper (N : ℕ) (u₁ u₂ : UpperIdx N → ℝ) :
    (unscaledGoeFromUpper N u₁ * unscaledGoeFromUpper N u₂).trace =
      2 * ∑ u : UpperIdx N, u₁ u * u₂ u := by
  have hsym₂ := isHermitian_unscaledGoeFromUpper N u₂
  have htr : (unscaledGoeFromUpper N u₁ * unscaledGoeFromUpper N u₂).trace =
      ∑ p : Fin N × Fin N, unscaledGoeFromUpper N u₁ p.1 p.2 *
        unscaledGoeFromUpper N u₂ p.1 p.2 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congr_fun (congr_fun hsym₂ j) i
    simp only [conjTranspose_apply, star_trivial] at hj
    rw [hj]
  rw [htr, ← Fintype.sum_subtype_add_sum_subtype (fun p : Fin N × Fin N ↦ p.1 ≤ p.2)]
  have hpart1 :
      ∑ u : UpperIdx N,
        unscaledGoeFromUpper N u₁ u.1.1 u.1.2 * unscaledGoeFromUpper N u₂ u.1.1 u.1.2 =
      ∑ u : UpperIdx N, (if u.1.1 = u.1.2 then 2 * (u₁ u * u₂ u) else u₁ u * u₂ u) := by
    refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
    change unscaledGoeFromUpper N u₁ i j * unscaledGoeFromUpper N u₂ i j =
      if i = j then 2 * (u₁ ⟨(i, j), hij⟩ * u₂ ⟨(i, j), hij⟩)
      else u₁ ⟨(i, j), hij⟩ * u₂ ⟨(i, j), hij⟩
    by_cases heq : i = j
    · subst heq
      simp only [unscaledGoeFromUpper, of_apply, ↓reduceIte]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        Real.sqrt 2 * u₁ ⟨(i, i), le_rfl⟩ * (Real.sqrt 2 * u₂ ⟨(i, i), le_rfl⟩)
          = (Real.sqrt 2 * Real.sqrt 2) * (u₁ ⟨(i, i), le_rfl⟩ * u₂ ⟨(i, i), le_rfl⟩) := by ring
        _ = 2 * (u₁ ⟨(i, i), le_rfl⟩ * u₂ ⟨(i, i), le_rfl⟩) := by rw [hs2]
    · simp [unscaledGoeFromUpper, heq, lt_of_le_of_ne hij heq]
  let swapLower : {p : Fin N × Fin N // ¬ p.1 ≤ p.2} ≃ {u : UpperIdx N // u.1.1 ≠ u.1.2} :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨⟨(j, i), (lt_of_not_ge hij).le⟩, (lt_of_not_ge hij).ne⟩
      invFun := fun ⟨⟨⟨j, i⟩, hji⟩, hne⟩ ↦ ⟨(i, j), not_le_of_gt (lt_of_le_of_ne hji hne)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  have hpart2 :
      ∑ v : {p : Fin N × Fin N // ¬ p.1 ≤ p.2},
        unscaledGoeFromUpper N u₁ v.1.1 v.1.2 * unscaledGoeFromUpper N u₂ v.1.1 v.1.2 =
      ∑ u : UpperIdx N, if u.1.1 = u.1.2 then 0 else u₁ u * u₂ u := by
    rw [Fintype.sum_equiv swapLower _
      (fun w : {u : UpperIdx N // u.1.1 ≠ u.1.2} ↦ u₁ w.1 * u₂ w.1)]
    · symm
      rw [← Fintype.sum_subtype_add_sum_subtype (fun u : UpperIdx N ↦ u.1.1 ≠ u.1.2)]
      have hdiag0 : ∑ w : {u : UpperIdx N // ¬ u.1.1 ≠ u.1.2},
          (if w.1.1.1 = w.1.1.2 then (0 : ℝ) else u₁ w.1 * u₂ w.1) = 0 :=
        Finset.sum_eq_zero fun ⟨u, hu⟩ _ ↦ by simp [not_ne_iff.mp hu]
      rw [hdiag0, add_zero]
      exact Finset.sum_congr rfl fun ⟨_, hu⟩ _ ↦ by simp [hu]
    · rintro ⟨⟨i, j⟩, hij⟩
      have hji : j < i := lt_of_not_ge hij
      simp [swapLower, unscaledGoeFromUpper, hji.ne', hji.not_gt]
  rw [hpart1, hpart2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : u.1.1 = u.1.2 <;> simp [h, two_mul]

private lemma isHermitian_orthogonal_conj {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ((O : Matrix (Fin N) (Fin N) ℝ) * A * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul (O : Matrix (Fin N) (Fin N) ℝ)ᴴ hA
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using h

/-- Conjugation by `O ∈ O(N)` acts as a linear isometry equivalence on
`EuclideanSpace ℝ (UpperIdx N)` in upper-triangular GOE coordinates. -/
private def orthogonalConjLinearIsometryEquiv {N : ℕ} (O : Matrix.orthogonalGroup (Fin N) ℝ) :
    EuclideanSpace ℝ (UpperIdx N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (UpperIdx N) := by
  let f : (UpperIdx N → ℝ) → (UpperIdx N → ℝ) := fun u ↦
    unscaledGoeUpperCoord N
      ((O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeFromUpper N u *
        (O : Matrix (Fin N) (Fin N) ℝ)ᵀ)
  have hadd_mat (u₁ u₂) : unscaledGoeFromUpper N (u₁ + u₂) =
      unscaledGoeFromUpper N u₁ + unscaledGoeFromUpper N u₂ := by
    ext i j; simp only [unscaledGoeFromUpper, of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  have hsmul_mat (c : ℝ) (u) : unscaledGoeFromUpper N (c • u) = c • unscaledGoeFromUpper N u := by
    ext i j; simp only [unscaledGoeFromUpper, of_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hadd_coord (A B) : unscaledGoeUpperCoord N (A + B) =
      unscaledGoeUpperCoord N A + unscaledGoeUpperCoord N B := by
    funext u; simp only [unscaledGoeUpperCoord, Pi.add_apply, Matrix.add_apply]; split_ifs <;> ring
  have hsmul_coord (c : ℝ) (A) : unscaledGoeUpperCoord N (c • A) =
      c • unscaledGoeUpperCoord N A := by
    funext u; simp only [unscaledGoeUpperCoord, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  let L : EuclideanSpace ℝ (UpperIdx N) →ₗ[ℝ] EuclideanSpace ℝ (UpperIdx N) :=
    { toFun := fun x ↦ WithLp.toLp 2 (f (WithLp.ofLp x))
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        change f (WithLp.ofLp x + WithLp.ofLp y) = f (WithLp.ofLp x) + f (WithLp.ofLp y)
        simp only [f, hadd_mat, Matrix.mul_add, Matrix.add_mul, hadd_coord]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2
        change f (c • WithLp.ofLp x) = c • f (WithLp.ofLp x)
        simp only [f, hsmul_mat, Matrix.mul_smul, Matrix.smul_mul, hsmul_coord] }
  have hO_orth : (O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp O.2
  have hnorm (x) : ‖L x‖ = ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hfx : unscaledGoeFromUpper N (f (WithLp.ofLp x)) =
          (O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeFromUpper N (WithLp.ofLp x) *
            (O : Matrix (Fin N) (Fin N) ℝ)ᵀ :=
        unscaledGoeFromUpper_upperCoord
          (isHermitian_orthogonal_conj O (isHermitian_unscaledGoeFromUpper N _))
      have htr1 := trace_mul_unscaledGoeFromUpper N (f (WithLp.ofLp x)) (f (WithLp.ofLp x))
      have htr2 := trace_mul_unscaledGoeFromUpper N (WithLp.ofLp x) (WithLp.ofLp x)
      have hconj_tr :
          (unscaledGoeFromUpper N (f (WithLp.ofLp x)) *
            unscaledGoeFromUpper N (f (WithLp.ofLp x))).trace =
          (unscaledGoeFromUpper N (WithLp.ofLp x) *
            unscaledGoeFromUpper N (WithLp.ofLp x)).trace := by
        rw [hfx]
        calc
          ((O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeFromUpper N (WithLp.ofLp x) *
              (O : Matrix (Fin N) (Fin N) ℝ)ᵀ *
            ((O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeFromUpper N (WithLp.ofLp x) *
              (O : Matrix (Fin N) (Fin N) ℝ)ᵀ)).trace
            = ((O : Matrix (Fin N) (Fin N) ℝ) * (unscaledGoeFromUpper N (WithLp.ofLp x) *
                ((O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ)) *
                unscaledGoeFromUpper N (WithLp.ofLp x)) *
                (O : Matrix (Fin N) (Fin N) ℝ)ᵀ).trace := by simp only [Matrix.mul_assoc]
          _ = ((O : Matrix (Fin N) (Fin N) ℝ) *
                (unscaledGoeFromUpper N (WithLp.ofLp x) *
                  unscaledGoeFromUpper N (WithLp.ofLp x)) *
                (O : Matrix (Fin N) (Fin N) ℝ)ᵀ).trace := by rw [hO_orth, Matrix.mul_one]
          _ = (unscaledGoeFromUpper N (WithLp.ofLp x) *
                unscaledGoeFromUpper N (WithLp.ofLp x)).trace := by
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hO_orth, Matrix.one_mul]
      rw [htr1, htr2] at hconj_tr
      have hsum : ∑ u : UpperIdx N, f (WithLp.ofLp x) u * f (WithLp.ofLp x) u =
          ∑ u : UpperIdx N, WithLp.ofLp x u * WithLp.ofLp x u := by linarith
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, sq] using hsum
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  exact LinearIsometry.toLinearIsometryEquiv ⟨L, hnorm⟩ rfl

private lemma continuous_unscaledGoeFromUpper (N : ℕ) : Continuous (unscaledGoeFromUpper N) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [unscaledGoeFromUpper, of_apply]; split_ifs <;> fun_prop

private lemma map_upper_gaussianMatrixMeasure (N : ℕ) :
    (gaussianMatrixMeasure N).map (fun g (u : UpperIdx N) ↦ g u.1) =
      Measure.pi fun _ : UpperIdx N ↦ gaussianReal 0 1 := by
  rw [gaussianMatrixMeasure_def]
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) (fun p : Fin N × Fin N ↦ p.1 ≤ p.2)
  have hf : (fun (g : Fin N × Fin N → ℝ) (u : UpperIdx N) ↦ g u.1) =
      Prod.fst ∘ ⇑(MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin N × Fin N ↦ ℝ) (fun p : Fin N × Fin N ↦ p.1 ≤ p.2)) := rfl
  rw [hf, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), hmp.map_eq,
    Measure.map_fst_prod]
  simp

/-- **Orthogonal invariance of the real unscaled GOE**: conjugating `unscaledGoeMatrixReal N`
by any deterministic orthogonal matrix `O ∈ O(N)` preserves its distribution under
`gaussianMatrixMeasure N`. -/
theorem map_unscaledGoeMatrixReal_conj_orthogonal {N : ℕ}
    (O : orthogonalGroup (Fin N) ℝ) :
    (gaussianMatrixMeasure N).map
        (fun g ↦ (O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeMatrixReal N g *
          (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) =
      (gaussianMatrixMeasure N).map (unscaledGoeMatrixReal N) := by
  let e := orthogonalConjLinearIsometryEquiv O
  let proj : (Fin N × Fin N → ℝ) → (UpperIdx N → ℝ) := fun g u ↦ g u.1
  have hmeas_proj : Measurable proj := Measurable.of_eval fun u ↦ measurable_pi_apply u.1
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (UpperIdx N → ℝ) →
      EuclideanSpace ℝ (UpperIdx N)) := (PiLp.continuous_toLp 2 _).measurable
  have hmeas_ofLp : Measurable (fun x : EuclideanSpace ℝ (UpperIdx N) ↦
      unscaledGoeFromUpper N (WithLp.ofLp x)) :=
    (continuous_unscaledGoeFromUpper N).measurable.comp (PiLp.continuous_ofLp 2 _).measurable
  have hpi : (gaussianMatrixMeasure N).map (WithLp.toLp 2 ∘ proj) =
      stdGaussian (EuclideanSpace ℝ (UpperIdx N)) := by
    rw [← Measure.map_map hmeas_toLp hmeas_proj, map_upper_gaussianMatrixMeasure N]
    exact map_pi_eq_stdGaussian (ι := UpperIdx N)
  have hcomp_lhs :
      (fun g ↦ (O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeMatrixReal N g *
          (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) =
      (fun x : EuclideanSpace ℝ (UpperIdx N) ↦ unscaledGoeFromUpper N (WithLp.ofLp x)) ∘
        e ∘ (WithLp.toLp 2 ∘ proj) := funext fun g ↦ by
    simp only [Function.comp_apply, e, orthogonalConjLinearIsometryEquiv,
      LinearIsometry.coe_toLinearIsometryEquiv, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, proj, unscaledGoeMatrixReal_eq_fromUpper]
    exact (unscaledGoeFromUpper_upperCoord
      (isHermitian_orthogonal_conj O (isHermitian_unscaledGoeFromUpper N _))).symm
  have hcomp_rhs : unscaledGoeMatrixReal N =
      (fun x : EuclideanSpace ℝ (UpperIdx N) ↦ unscaledGoeFromUpper N (WithLp.ofLp x)) ∘
        (WithLp.toLp 2 ∘ proj) := funext (unscaledGoeMatrixReal_eq_fromUpper N)
  rw [hcomp_lhs, hcomp_rhs,
    ← Measure.map_map hmeas_ofLp (e.continuous.measurable.comp (hmeas_toLp.comp hmeas_proj)),
    ← Measure.map_map e.continuous.measurable (hmeas_toLp.comp hmeas_proj),
    hpi, stdGaussian_map e, ← hpi, Measure.map_map hmeas_ofLp (hmeas_toLp.comp hmeas_proj)]

/-- Complex conjugate transpose of a real matrix mapped into `ℂ` equals the complexification of
its transpose. -/
theorem star_map_ofReal_matrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    star (M.map Complex.ofReal) = Mᵀ.map Complex.ofReal := by
  ext i j
  simp [transpose_apply]

/-- **Orthogonal invariance of the complex-embedded unscaled GOE**: conjugating
`unscaledGoeMatrix N` by the complexification of any `O ∈ O(N)` preserves its distribution
under `gaussianMatrixMeasure N`. -/
theorem map_unscaledGoeMatrix_conj_orthogonal {N : ℕ}
    (O : orthogonalGroup (Fin N) ℝ) :
    (gaussianMatrixMeasure N).map
        (fun g ↦ ((O : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal) * unscaledGoeMatrix N g *
          star ((O : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal)) =
      (gaussianMatrixMeasure N).map (unscaledGoeMatrix N) := by
  let toC : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℂ := fun M ↦ M.map Complex.ofReal
  have hmeas_toC : Measurable toC :=
    (continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i))).measurable
  have hconj_real_meas : Measurable (fun g ↦
      (O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeMatrixReal N g *
        (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) :=
    ((continuous_const.mul (continuous_unscaledGoeMatrixReal N)).mul
      continuous_const).measurable
  have hcomp_lhs :
      (fun g ↦ ((O : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal) * unscaledGoeMatrix N g *
          star ((O : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal)) =
      toC ∘ (fun g ↦ (O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeMatrixReal N g *
        (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) := funext fun g ↦ by
    ext i j
    rw [star_map_ofReal_matrix]
    simp only [Function.comp_apply, toC, unscaledGoeMatrix_eq_map_real, Matrix.mul_apply,
      map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hcomp_rhs : unscaledGoeMatrix N = toC ∘ unscaledGoeMatrixReal N :=
    funext (unscaledGoeMatrix_eq_map_real N)
  rw [hcomp_lhs, hcomp_rhs,
    ← Measure.map_map hmeas_toC hconj_real_meas, map_unscaledGoeMatrixReal_conj_orthogonal O,
    Measure.map_map hmeas_toC (continuous_unscaledGoeMatrixReal N).measurable]

/-! ### Dumitriu--Edelman `β = 1` tridiagonal measure -/

/-- The Dumitriu--Edelman (`β = 1`) product distribution on tridiagonal parameters `(a, b)`:
independent `N(0, 2)` diagonal entries and independent `χ_{N - 1 - j}` subdiagonal entries. -/
def goeTridiagMeasure (N : ℕ) : Measure ((Fin N → ℝ) × (Fin (N - 1) → ℝ)) :=
  (Measure.pi fun _ : Fin N ↦ gaussianReal 0 2).prod
    (Measure.pi fun j : Fin (N - 1) ↦ chiMeasure ((N - 1 - j.val : ℕ) : ℝ) 1)

/-- Definitional expansion of `ProbabilityTheory.goeTridiagMeasure`. -/
theorem goeTridiagMeasure_def (N : ℕ) :
    goeTridiagMeasure N =
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 2).prod
        (Measure.pi fun j : Fin (N - 1) ↦ chiMeasure ((N - 1 - j.val : ℕ) : ℝ) 1) := by rfl

/-- `goeTridiagMeasure N` is a probability measure for every `N`. -/
instance isProbabilityMeasure_goeTridiagMeasure (N : ℕ) :
    IsProbabilityMeasure (goeTridiagMeasure N) := by
  rw [goeTridiagMeasure_def]
  have hchi : ∀ j : Fin (N - 1),
      IsProbabilityMeasure (chiMeasure ((N - 1 - j.val : ℕ) : ℝ) 1) :=
    fun j ↦ isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  infer_instance

private lemma continuous_realTridiagMatrixReal (n : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin (n - 1) → ℝ) ↦ realTridiagMatrixReal n p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [realTridiagMatrixReal_apply]; split_ifs <;> fun_prop

/-! ### Real Householder orthogonal reflection and recursive tridiagonalization -/

/-- Orthogonal Householder matrix `O(v) ∈ O(m + 1)` mapping `v : Fin (m + 1) → ℝ` to
`vecL2Norm v • e₀`. -/
private def householderOrthogonal {m : ℕ} (v : Fin (m + 1) → ℝ) :
    Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
  ⟨householderUnit v, by
    rw [Matrix.mem_orthogonalGroup_iff']
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_mul_householderUnit v⟩

private lemma householderOrthogonal_mulVec {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (householderOrthogonal v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v =
      vecL2Norm v • Pi.single 0 1 := by
  simpa [householderOrthogonal] using householderUnit_mulVec v

private lemma measurable_householderOrthogonal {m : ℕ} :
    Measurable (fun v : Fin (m + 1) → ℝ ↦
      (householderOrthogonal v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :=
  measurable_householderUnit (𝕜 := ℝ) (m := m)

/-- Real matrix block embedding `A ↦ diag(1, A)`. -/
private def blockMatReal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ A i' j') j) i

private lemma blockMatReal_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    blockMatReal A * blockMatReal B = blockMatReal (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockMatReal, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockMatReal_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (blockMatReal A)ᵀ = blockMatReal Aᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockMatReal]

private lemma blockMatReal_one {m : ℕ} : blockMatReal (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockMatReal, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm]

/-- Block-diagonal orthogonal embedding `O ↦ diag(1, O)` from `O(m)` to `O(m + 1)`. -/
private def blockOrthogonal {m : ℕ} (O : Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
  ⟨blockMatReal (O : Matrix (Fin m) (Fin m) ℝ), by
    rw [Matrix.mem_orthogonalGroup_iff', blockMatReal_transpose, blockMatReal_mul,
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp O.2, blockMatReal_one]⟩

private lemma blockOrthogonal_mul_conj {m : ℕ} (O : Matrix.orthogonalGroup (Fin m) ℝ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    let R := (blockOrthogonal O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * M *
      (blockOrthogonal O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ
    R 0 0 = M 0 0 ∧
    (∀ i : Fin m, R i.succ 0 = ((O : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun k ↦ M k.succ 0) i) ∧
    (∀ j : Fin m, R 0 j.succ =
      ((fun k : Fin m ↦ M 0 k.succ) ᵥ* (O : Matrix (Fin m) (Fin m) ℝ)ᵀ) j) ∧
    R.submatrix Fin.succ Fin.succ =
      (O : Matrix (Fin m) (Fin m) ℝ) * M.submatrix Fin.succ Fin.succ *
        (O : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [blockOrthogonal, blockMatReal, Function.swap, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i
    simp [blockOrthogonal, blockMatReal, Function.swap, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.mulVec, dotProduct]
  · intro j
    simp [blockOrthogonal, blockMatReal, Function.swap, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.vecMul, dotProduct]
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, blockOrthogonal,
      blockMatReal, of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add,
      transpose_apply, mul_zero]

/-- Recursive Householder tridiagonalizing orthogonal matrix for an `n × n` real matrix,
fixing `e₀` when `n ≥ 1`. -/
private def tridiagOrthogonal : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ →
    Matrix.orthogonalGroup (Fin n) ℝ
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, M =>
    let v : Fin (m + 1) → ℝ := fun i ↦ M 0 i.succ
    let O₁ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ := householderOrthogonal v
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      (O₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * M.submatrix Fin.succ Fin.succ *
        (O₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ
    blockOrthogonal (tridiagOrthogonal (m + 1) M₁ * O₁)

private lemma tridiagOrthogonal_mulVec_zero :
    ∀ (n : ℕ) (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ),
      (tridiagOrthogonal n M : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single ⟨0, hn⟩ 1 =
        Pi.single ⟨0, hn⟩ 1
  | 0, hn, _ => absurd hn (lt_irrefl 0)
  | 1, _, _ => by funext i; rw [Fin.eq_zero i]; simp [tridiagOrthogonal]
  | m + 2, _, M => by
      funext i
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
        simp [tridiagOrthogonal, blockOrthogonal, blockMatReal, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ]

private lemma measurable_real_matrix_mul {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x * g x) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    ((Matrix.measurable_apply (i := i) (j := k)).comp hf).mul
      ((Matrix.measurable_apply (i := k) (j := j)).comp hg)

private lemma measurable_real_matrix_transpose {n : ℕ} {α : Type*} [MeasurableSpace α]
    {f : α → Matrix (Fin n) (Fin n) ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ (f x)ᵀ) :=
  Matrix.measurable_iff.mpr fun i j ↦ (Matrix.measurable_apply (i := j) (j := i)).comp hf

private lemma measurable_tridiagOrthogonal :
    ∀ n : ℕ, Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      (tridiagOrthogonal n M : Matrix (Fin n) (Fin n) ℝ))
  | 0 => measurable_const
  | 1 => measurable_const
  | m + 2 => by
    let vFn (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : Fin (m + 1) → ℝ := fun i ↦ M 0 i.succ
    let O₁Fn (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      householderOrthogonal (vFn M)
    let M₁Fn (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      O₁Fn M * M.submatrix Fin.succ Fin.succ * (O₁Fn M)ᵀ
    have hv : Measurable vFn :=
      Measurable.of_eval fun i ↦ Matrix.measurable_apply (i := 0) (j := i.succ)
    have hO₁ : Measurable O₁Fn := measurable_householderOrthogonal.comp hv
    have hsub : Measurable (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ ↦
        M.submatrix Fin.succ Fin.succ) :=
      Matrix.measurable_iff.mpr fun i j ↦ Matrix.measurable_apply (i := i.succ) (j := j.succ)
    have hM₁ : Measurable M₁Fn :=
      measurable_real_matrix_mul (measurable_real_matrix_mul hO₁ hsub)
        (measurable_real_matrix_transpose hO₁)
    have hprod : Measurable (fun M ↦
        (tridiagOrthogonal (m + 1) (M₁Fn M) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * O₁Fn M) :=
      measurable_real_matrix_mul ((measurable_tridiagOrthogonal (m + 1)).comp hM₁) hO₁
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact (Matrix.measurable_apply (i := i') (j := j')).comp hprod

/-- Recursive Householder tridiagonalization `M ↦ O(M) * M * O(M)ᵀ` over `ℝ`. -/
private def tridiagConjReal (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (tridiagOrthogonal n M : Matrix (Fin n) (Fin n) ℝ) * M *
    (tridiagOrthogonal n M : Matrix (Fin n) (Fin n) ℝ)ᵀ

private lemma measurable_tridiagConjReal (n : ℕ) : Measurable (tridiagConjReal n) := by
  have hO := measurable_tridiagOrthogonal n
  exact measurable_real_matrix_mul (measurable_real_matrix_mul hO measurable_id)
    (measurable_real_matrix_transpose hO)

/-- Bordering an `(m + 1) × (m + 1)` real matrix by top-left entry `a₀` and first
subdiagonal `b₀`. -/
private def borderTridiagReal (m : ℕ) (a₀ b₀ : ℝ)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases a₀ (fun j' ↦ if j' = 0 then b₀ else 0) j)
      (fun i' ↦ Fin.cases (if i' = 0 then b₀ else 0) (fun j' ↦ B i' j') j) i

private lemma borderTridiagReal_realTridiagMatrixReal (m : ℕ) (a₀ b₀ : ℝ)
    (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    borderTridiagReal m a₀ b₀ (realTridiagMatrixReal (m + 1) a b) =
      realTridiagMatrixReal (m + 2) (Fin.cons a₀ a) (Fin.cons b₀ b) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [borderTridiagReal, realTridiagMatrixReal_apply]
  · simp only [borderTridiagReal, of_apply, Fin.cases_zero, Fin.cases_succ,
      realTridiagMatrixReal_apply]
    by_cases hj : j' = 0
    · subst hj; simp
    · have hjne : (0 : Fin (m + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      have hj1 : ¬ (0 : Fin (m + 2)).val + 1 = j'.succ.val := by
        intro h; apply hj; ext; simp at h; omega
      have hj2 : ¬ j'.succ.val + 1 = (0 : Fin (m + 2)).val := by simp
      rw [ite_eq_right hj, ite_eq_right hjne, dite_eq_right hj1, dite_eq_right hj2]
  · simp only [borderTridiagReal, of_apply, Fin.cases_zero, Fin.cases_succ,
      realTridiagMatrixReal_apply]
    by_cases hi : i' = 0
    · subst hi; simp
    · have hine : i'.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero i'
      have hi1 : ¬ i'.succ.val + 1 = (0 : Fin (m + 2)).val := by simp
      have hi2 : ¬ (0 : Fin (m + 2)).val + 1 = i'.succ.val := by
        intro h; apply hi; ext; simp at h; omega
      rw [ite_eq_right hi, ite_eq_right hine, dite_eq_right hi1, dite_eq_right hi2]
  · simp only [borderTridiagReal, of_apply, Fin.cases_succ, realTridiagMatrixReal_apply]
    by_cases hij : i' = j'
    · subst hij; simp
    · have hij' : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_injective _ h)
      rw [ite_eq_right hij, ite_eq_right hij']
      by_cases h1 : i'.val + 1 = j'.val
      · have h1' : i'.succ.val + 1 = j'.succ.val := by simp [h1]
        rw [dite_eq_left h1, dite_eq_left h1']
        have hidx : (⟨i'.succ.val, by omega⟩ : Fin (m + 1)) =
            (⟨i'.val, by omega⟩ : Fin m).succ := by ext; simp
        rw [hidx, Fin.cons_succ]
      · have h1' : ¬ i'.succ.val + 1 = j'.succ.val := by simp [h1]
        rw [dite_eq_right h1, dite_eq_right h1']
        by_cases h2 : j'.val + 1 = i'.val
        · have h2' : j'.succ.val + 1 = i'.succ.val := by simp [h2]
          rw [dite_eq_left h2, dite_eq_left h2']
          have hidx : (⟨j'.succ.val, by omega⟩ : Fin (m + 1)) =
              (⟨j'.val, by omega⟩ : Fin m).succ := by ext; simp
          rw [hidx, Fin.cons_succ]
        · have h2' : ¬ j'.succ.val + 1 = i'.succ.val := by simp [h2]
          rw [dite_eq_right h2, dite_eq_right h2']

private lemma tridiagConjReal_succ_succ {m : ℕ} {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hM : M.IsHermitian) :
    let v : Fin (m + 1) → ℝ := fun i ↦ M 0 i.succ
    let O₁ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ := householderOrthogonal v
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      (O₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * M.submatrix Fin.succ Fin.succ *
        (O₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ
    tridiagConjReal (m + 2) M =
      borderTridiagReal m (M 0 0) (vecL2Norm v) (tridiagConjReal (m + 1) M₁) := by
  intro v O₁ M₁
  have hcol0 : (fun k : Fin (m + 1) ↦ M k.succ 0) = v := funext fun k ↦ by
    have h := congr_fun (congr_fun hM k.succ) 0
    simpa [v, conjTranspose_apply] using h.symm
  let O₂ := tridiagOrthogonal (m + 1) M₁
  have hO_mul : ((O₂ * O₁ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      (O₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
        (O₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := rfl
  have hblock := blockOrthogonal_mul_conj (O₂ * O₁) M
  have hO₂O₁v :
      ((O₂ * O₁ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v =
      vecL2Norm v • Pi.single 0 1 := by
    have h0 : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
    rw [hO_mul, ← Matrix.mulVec_mulVec, householderOrthogonal_mulVec v, Matrix.mulVec_smul, h0]
    exact congrArg _ (tridiagOrthogonal_mulVec_zero (m + 1) (Nat.succ_pos m) M₁)
  ext i j
  change ((blockOrthogonal (O₂ * O₁) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) * M *
    (blockOrthogonal (O₂ * O₁) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)ᵀ) i j =
    borderTridiagReal m (M 0 0) (vecL2Norm v) (tridiagConjReal (m + 1) M₁) i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [hblock.1]; simp [borderTridiagReal]
  · rw [hblock.2.2.1 j']
    have hrow_eq :
        v ᵥ* ((O₂ * O₁ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ =
        ((O₂ * O₁ : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v := by
      funext k; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    change (v ᵥ* _) j' = _
    rw [hrow_eq, hO₂O₁v]
    simp only [borderTridiagReal, of_apply, Fin.cases_zero, Fin.cases_succ]
    by_cases hj : j' = 0 <;> simp [hj]
  · rw [hblock.2.1 i', hcol0, hO₂O₁v]
    simp only [borderTridiagReal, of_apply, Fin.cases_zero, Fin.cases_succ]
    by_cases hi : i' = 0 <;> simp [hi]
  · have hsub := congr_fun (congr_fun hblock.2.2.2 i') j'
    simp only [Matrix.submatrix_apply, hO_mul, Matrix.transpose_mul] at hsub
    rw [hsub]
    simp only [borderTridiagReal, of_apply, Fin.cases_succ, tridiagConjReal, M₁, O₂,
      Matrix.mul_assoc]

/-! ### Product-measure Fubini invariance and inductive `β = 1` tridiagonal law -/

/-- Pushing a product measure `μ₁ × μ₂` forward by `(x, y) ↦ (f x, T x y)` when `μ₂.map (T x) = ν`
for every `x` yields `(μ₁.map f) × ν`. -/
private lemma map_prod_fiber_eq {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ₁ : Measure α} {μ₂ : Measure β} {ν : Measure δ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    {f : α → γ} {T : α → β → δ} (hf : Measurable f) (hT : Measurable (Function.uncurry T))
    (hfib : ∀ x, μ₂.map (T x) = ν) :
    (μ₁.prod μ₂).map (fun p : α × β ↦ (f p.1, T p.1 p.2)) = (μ₁.map f).prod ν := by
  have hmeas : Measurable (fun p : α × β ↦ (f p.1, T p.1 p.2)) :=
    (hf.comp measurable_fst).prodMk hT
  have hprob_map : IsProbabilityMeasure (μ₁.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht)),
    Measure.prod_prod, Measure.map_apply hf hs]
  have hsec (x : α) :
      μ₂ (Prod.mk x ⁻¹' ((fun p : α × β ↦ (f p.1, T p.1 p.2)) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ ν t) (f x) := by
    by_cases hfx : f x ∈ s
    · have hTx : Measurable (T x) := hT.comp (measurable_const.prodMk measurable_id)
      rw [Set.indicator_of_mem hfx, ← hfib x, Measure.map_apply hTx ht]
      congr 1; ext y; simp [hfx]
    · rw [Set.indicator_of_notMem hfx]
      have hemp : Prod.mk x ⁻¹' ((fun p : α × β ↦ (f p.1, T p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y; simp [hfx]
      rw [hemp, measure_empty]
  simp_rw [hsec]
  rw [show (fun x ↦ s.indicator (fun _ ↦ ν t) (f x)) =
      (f ⁻¹' s).indicator (fun _ ↦ ν t) by funext x; by_cases h : f x ∈ s <;> simp [h]]
  rw [lintegral_indicator (hf hs), setLIntegral_const, mul_comm]

/-- Splitting `Fin (m + 2) × Fin (m + 2)` into `(0, 0)`, the `m + 1` first-row off-diagonal
entries `(0, k.succ)`, the lower-right `(m + 1) × (m + 1)` block, and the unused `m + 1`
first-column entries `(k.succ, 0)`. -/
private def splitGoeIndex (m : ℕ) :
    Fin (m + 2) × Fin (m + 2) ≃
      Unit ⊕ (Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1))) ⊕ Fin (m + 1) where
  toFun p :=
    Fin.cases (Fin.cases (Sum.inl ()) (fun j' ↦ Sum.inr (Sum.inl (Sum.inl j'))) p.2)
      (fun i' ↦ Fin.cases (Sum.inr (Sum.inr i'))
        (fun j' ↦ Sum.inr (Sum.inl (Sum.inr (i', j')))) p.2) p.1
  invFun
    | Sum.inl () => (0, 0)
    | Sum.inr (Sum.inl (Sum.inl j')) => (0, j'.succ)
    | Sum.inr (Sum.inl (Sum.inr (i', j'))) => (i'.succ, j'.succ)
    | Sum.inr (Sum.inr i') => (i'.succ, 0)
  left_inv := fun ⟨i, j⟩ ↦ by
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> rfl
  right_inv := fun s ↦ by rcases s with ⟨⟩ | ((j' | ⟨i', j'⟩) | i') <;> rfl

/-- Projecting `gaussianMatrixMeasure (m + 2)` onto the three independent Gaussian blocks used by
`unscaledGoeMatrixReal (m + 2)`, discarding the unused strictly lower entries `g (i.succ, 0)`. -/
private def splitGoeArray (m : ℕ) (g : Fin (m + 2) × Fin (m + 2) → ℝ) :
    ℝ × (Fin (m + 1) → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) :=
  (g (0, 0), fun i ↦ g (0, i.succ), fun p ↦ g (p.1.succ, p.2.succ))

private lemma map_sqrt2_gaussianReal :
    (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt 2 * x) = gaussianReal 0 2 := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · rw [mul_one]; exact NNReal.eq (Real.sq_sqrt zero_le_two)

private lemma map_splitGoeArray (m : ℕ) :
    (gaussianMatrixMeasure (m + 2)).map (splitGoeArray m) =
      (gaussianReal 0 1).prod
        ((stdRealVecMeasure (m + 1)).prod (gaussianMatrixMeasure (m + 1))) := by
  let e := splitGoeIndex m
  let S := Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1))
  let R := S ⊕ Fin (m + 1)
  let T := Unit ⊕ R
  have h1 : (gaussianMatrixMeasure (m + 2)).map (fun g (s : T) ↦ g (e.symm s)) =
      Measure.pi (fun _ : T ↦ gaussianReal 0 1) := by
    rw [gaussianMatrixMeasure_def, show (fun (g : Fin (m + 2) × Fin (m + 2) → ℝ) (s : T) ↦
        g (e.symm s)) = ⇑(MeasurableEquiv.piCongrLeft (fun _ : T ↦ ℝ) e) by
      funext g s; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]]
    exact (MeasureTheory.measurePreserving_piCongrLeft (fun _ : T ↦ gaussianReal 0 1) e).map_eq
  have h2 := (measurePreserving_sumPiEquivProdPi (fun _ : T ↦ gaussianReal 0 1)).map_eq
  have h3 := (measurePreserving_sumPiEquivProdPi (fun _ : R ↦ gaussianReal 0 1)).map_eq
  have h4 := (measurePreserving_sumPiEquivProdPi (fun _ : S ↦ gaussianReal 0 1)).map_eq
  have hunit : (Measure.pi fun _ : Unit ↦ gaussianReal 0 1).map (fun f ↦ f ()) =
      gaussianReal 0 1 := by
    simpa using (MeasureTheory.measurePreserving_funUnique (gaussianReal 0 1) Unit).map_eq
  let ψ₁ : (T → ℝ) → (Unit → ℝ) × (R → ℝ) := MeasurableEquiv.sumPiEquivProdPi (fun _ : T ↦ ℝ)
  let eR : (R → ℝ) → (S → ℝ) × (Fin (m + 1) → ℝ) := MeasurableEquiv.sumPiEquivProdPi (fun _ : R ↦ ℝ)
  let eS : (S → ℝ) → (Fin (m + 1) → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : S ↦ ℝ)
  let ψ₂ := eS ∘ Prod.fst ∘ eR
  have hmeas0 : Measurable (fun g : Fin (m + 2) × Fin (m + 2) → ℝ ↦ fun s : T ↦ g (e.symm s)) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (e.symm s)
  have hmeas1 : Measurable ψ₁ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : T ↦ ℝ)).measurable
  have hmeas_eR : Measurable eR := (MeasurableEquiv.sumPiEquivProdPi (fun _ : R ↦ ℝ)).measurable
  have hmeas_eS : Measurable eS := (MeasurableEquiv.sumPiEquivProdPi (fun _ : S ↦ ℝ)).measurable
  have hmeas_ψ₂ : Measurable ψ₂ := hmeas_eS.comp (measurable_fst.comp hmeas_eR)
  have hψ₂_map : (Measure.pi fun _ : R ↦ gaussianReal 0 1).map ψ₂ =
      (stdRealVecMeasure (m + 1)).prod (gaussianMatrixMeasure (m + 1)) := by
    dsimp only [ψ₂]
    rw [← Measure.map_map hmeas_eS (measurable_fst.comp hmeas_eR),
      ← Measure.map_map measurable_fst hmeas_eR]
    change (((Measure.pi fun _ : R ↦ gaussianReal 0 1).map
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : R ↦ ℝ))).map Prod.fst).map
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : S ↦ ℝ)) = _
    rw [h3, Measure.map_fst_prod, measure_univ, one_smul, h4,
      stdRealVecMeasure_def, gaussianMatrixMeasure_def]
  have hcomp : splitGoeArray m = (Prod.map (fun f ↦ f ()) ψ₂) ∘ ψ₁ ∘ (fun g s ↦ g (e.symm s)) := rfl
  rw [hcomp, ← Measure.map_map ((measurable_pi_apply ()).prodMap hmeas_ψ₂) (hmeas1.comp hmeas0),
    ← Measure.map_map hmeas1 hmeas0, h1, h2]
  simp only [← Measure.map_prod_map _ _ (measurable_pi_apply ()) hmeas_ψ₂, hunit, hψ₂_map]

private lemma measurable_finCons {m : ℕ} :
    Measurable (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  Measurable.of_eval fun i ↦
    Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
      (fun j ↦ by simp only [Fin.cons_succ]; fun_prop) i

private lemma goeTridiagMeasure_succ_succ (m : ℕ) :
    goeTridiagMeasure (m + 2) =
      ((gaussianReal 0 2).prod
        ((chiMeasure ((m + 1 : ℕ) : ℝ) 1).prod (goeTridiagMeasure (m + 1)))).map
        (fun q : ℝ × ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1 - 1) → ℝ)) ↦
          (Fin.cons q.1 q.2.2.1, Fin.cons q.2.1 q.2.2.2)) := by
  have hcons_a :
      ((gaussianReal 0 2).prod (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 2)).map
        (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ Fin.cons p.1 p.2) =
      Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 2 := by
    rw [show (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ Fin.cons p.1 p.2) =
        ⇑(Fin.consEquiv fun _ : Fin (m + 2) ↦ ℝ) from funext fun ⟨_, _⟩ ↦ rfl]
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.zero_succAbove] using (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 2) ↦ gaussianReal 0 2) 0).symm.map_eq
  have hcons_b :
      ((chiMeasure ((m + 1 : ℕ) : ℝ) 1).prod
        (Measure.pi fun j : Fin m ↦ chiMeasure ((m - j.val : ℕ) : ℝ) 1)).map
        (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons p.1 p.2) =
      Measure.pi fun j : Fin (m + 1) ↦ chiMeasure ((m + 1 - j.val : ℕ) : ℝ) 1 := by
    have hprob_m1 : ∀ j : Fin (m + 1),
        IsProbabilityMeasure (chiMeasure ((m + 1 - j.val : ℕ) : ℝ) 1) :=
      fun j ↦ isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
    rw [show (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons p.1 p.2) =
        ⇑(Fin.consEquiv fun _ : Fin (m + 1) ↦ ℝ) from funext fun ⟨_, _⟩ ↦ rfl]
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.zero_succAbove, Nat.succ_sub_succ_eq_sub] using
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun j : Fin (m + 1) ↦ chiMeasure ((m + 1 - j.val : ℕ) : ℝ) 1) 0).symm.map_eq
  have hprob_0 : IsProbabilityMeasure (chiMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  have hprob_m : ∀ j : Fin m, IsProbabilityMeasure (chiMeasure ((m - j.val : ℕ) : ℝ) 1) :=
    fun j ↦ isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  rw [goeTridiagMeasure_def, goeTridiagMeasure_def]
  change (Measure.pi fun _ : Fin (m + 2) ↦ gaussianReal 0 2).prod
    (Measure.pi fun j : Fin (m + 1) ↦ chiMeasure ((m + 1 - j.val : ℕ) : ℝ) 1) = _
  rw [← hcons_a, ← hcons_b, Measure.map_prod_map _ _ measurable_finCons measurable_finCons]
  set μa₀ := gaussianReal 0 2
  set μa := Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 2
  set μb₀ := chiMeasure ((m + 1 : ℕ) : ℝ) 1
  set μb := Measure.pi fun j : Fin m ↦ chiMeasure ((m - j.val : ℕ) : ℝ) 1
  have hstep1 : MeasurePreserving
      (fun r : ℝ × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦ (r.2.1, (r.1, r.2.2)))
      (μb₀.prod (μa.prod μb)) (μa.prod (μb₀.prod μb)) :=
    (MeasureTheory.measurePreserving_prodAssoc μa μb₀ μb).comp
      (((Measure.measurePreserving_swap (μ := μb₀) (ν := μa)).prod (MeasurePreserving.id μb)).comp
        (MeasureTheory.measurePreserving_prodAssoc μb₀ μa μb).symm)
  have hre : (μa₀.prod (μb₀.prod (μa.prod μb))).map
      (fun q : ℝ × ℝ × ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) ↦ ((q.1, q.2.2.1), (q.2.1, q.2.2.2))) =
      (μa₀.prod μa).prod (μb₀.prod μb) :=
    ((MeasureTheory.measurePreserving_prodAssoc μa₀ μa (μb₀.prod μb)).symm.comp
      ((MeasurePreserving.id μa₀).prod hstep1)).map_eq
  rw [← hre, Measure.map_map (measurable_finCons.prodMap measurable_finCons) (by fun_prop)]
  rfl

private lemma map_tridiagConjReal_one :
    (gaussianMatrixMeasure 1).map (fun g ↦ tridiagConjReal 1 (unscaledGoeMatrixReal 1 g)) =
      (goeTridiagMeasure 1).map (fun p ↦ realTridiagMatrixReal 1 p.1 p.2) := by
  have h1 : (fun g : Fin 1 × Fin 1 → ℝ ↦ tridiagConjReal 1 (unscaledGoeMatrixReal 1 g)) =
      (fun a : Fin 1 → ℝ ↦ realTridiagMatrixReal 1 a Fin.elim0) ∘
        (fun g _ ↦ Real.sqrt 2 * g (0, 0)) := by
    funext g; ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [tridiagConjReal, tridiagOrthogonal]
  have hmeas_c : Measurable (fun (x : ℝ) (_ : Fin 1) ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hmap_a : (gaussianMatrixMeasure 1).map (fun g (_ : Fin 1) ↦ Real.sqrt 2 * g (0, 0)) =
      Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 2 := by
    have heval : (gaussianMatrixMeasure 1).map (fun g : Fin 1 × Fin 1 → ℝ ↦ g (0, 0)) =
        gaussianReal 0 1 := by
      rw [gaussianMatrixMeasure_def]
      exact (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)).map_eq
    have huniq : (gaussianReal 0 2).map (fun (x : ℝ) (_ : Fin 1) ↦ x) =
        Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 2 := by
      symm; refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply hmeas_c (MeasurableSet.univ_pi hs),
        show (fun (x : ℝ) (_ : Fin 1) ↦ x) ⁻¹' Set.univ.pi s = s 0 by
          ext x; simp [Fin.forall_fin_one],
        Fin.prod_univ_one]
    have hmeas_s : Measurable (fun x : ℝ ↦ Real.sqrt 2 * x) := by fun_prop
    rw [show (fun (g : Fin 1 × Fin 1 → ℝ) (_ : Fin 1) ↦ Real.sqrt 2 * g (0, 0)) =
        (fun (x : ℝ) (_ : Fin 1) ↦ x) ∘ (fun x : ℝ ↦ Real.sqrt 2 * x) ∘
          (fun g : Fin 1 × Fin 1 → ℝ ↦ g (0, 0)) from rfl,
      ← Measure.map_map hmeas_c (hmeas_s.comp (measurable_pi_apply (0, 0))),
      ← Measure.map_map hmeas_s (measurable_pi_apply (0, 0)), heval, map_sqrt2_gaussianReal, huniq]
  have hmeas_tr1 : Measurable (fun a : Fin 1 → ℝ ↦ realTridiagMatrixReal 1 a Fin.elim0) :=
    (continuous_realTridiagMatrixReal 1).measurable.comp (measurable_id.prodMk measurable_const)
  have hmeas_ga : Measurable (fun (g : Fin 1 × Fin 1 → ℝ) (_ : Fin 1) ↦ Real.sqrt 2 * g (0, 0)) :=
    Measurable.of_eval fun _ ↦
      (measurable_const : Measurable fun _ : Fin 1 × Fin 1 → ℝ ↦ Real.sqrt 2).mul
        (measurable_pi_apply (0, 0))
  rw [h1, ← Measure.map_map hmeas_tr1 hmeas_ga, hmap_a,
    show (fun p : (Fin 1 → ℝ) × (Fin 0 → ℝ) ↦ realTridiagMatrixReal 1 p.1 p.2) =
      (fun a : Fin 1 → ℝ ↦ realTridiagMatrixReal 1 a Fin.elim0) ∘ Prod.fst by
      funext ⟨a, b⟩; congr 1; funext i; exact Fin.elim0 i,
    ← Measure.map_map hmeas_tr1 measurable_fst, goeTridiagMeasure_def, Measure.map_fst_prod]
  simp

private lemma measurable_borderTridiagReal (m : ℕ) :
    Measurable (fun q : (ℝ × ℝ) × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦
      borderTridiagReal m q.1.1 q.1.2 q.2) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · exact measurable_fst.comp measurable_fst
  · by_cases hj : j' = 0 <;>
        simp only [borderTridiagReal, of_apply, Fin.cases_zero, Fin.cases_succ, hj, ↓reduceIte]
    · exact measurable_snd.comp measurable_fst
    · exact measurable_const
  · by_cases hi : i' = 0 <;>
        simp only [borderTridiagReal, of_apply, Fin.cases_zero, Fin.cases_succ, hi, ↓reduceIte]
    · exact measurable_snd.comp measurable_fst
    · exact measurable_const
  · exact (Matrix.measurable_apply (i := i') (j := j')).comp measurable_snd

private lemma map_tridiagConjReal_succ_succ (m : ℕ)
    (hih : (gaussianMatrixMeasure (m + 1)).map
        (fun g ↦ tridiagConjReal (m + 1) (unscaledGoeMatrixReal (m + 1) g)) =
      (goeTridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2)) :
    (gaussianMatrixMeasure (m + 2)).map
        (fun g ↦ tridiagConjReal (m + 2) (unscaledGoeMatrixReal (m + 2) g)) =
      (goeTridiagMeasure (m + 2)).map (fun p ↦ realTridiagMatrixReal (m + 2) p.1 p.2) := by
  let O₁Of (v : Fin (m + 1) → ℝ) : orthogonalGroup (Fin (m + 1)) ℝ := householderOrthogonal v
  let Tfn (v : Fin (m + 1) → ℝ) (g' : Fin (m + 1) × Fin (m + 1) → ℝ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    tridiagConjReal (m + 1)
      ((O₁Of v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * unscaledGoeMatrixReal (m + 1) g' *
        (O₁Of v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ)
  let F : ℝ × (Fin (m + 1) → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) →
      (ℝ × ℝ) × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun q ↦ ((Real.sqrt 2 * q.1, vecL2Norm q.2.1), Tfn q.2.1 q.2.2)
  have hfactor :
      (fun g ↦ tridiagConjReal (m + 2) (unscaledGoeMatrixReal (m + 2) g)) =
      (fun q : (ℝ × ℝ) × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦
        borderTridiagReal m q.1.1 q.1.2 q.2) ∘ F ∘ splitGoeArray m := funext fun g ↦ by
    have hstep := tridiagConjReal_succ_succ (isHermitian_unscaledGoeMatrixReal (m + 2) g)
    have hv_eq : (fun i : Fin (m + 1) ↦ unscaledGoeMatrixReal (m + 2) g 0 i.succ) =
        (splitGoeArray m g).2.1 := funext fun i ↦ by
      simp [unscaledGoeMatrixReal_apply, splitGoeArray, (Fin.succ_ne_zero i).symm, Fin.succ_pos]
    have hsub_eq : (unscaledGoeMatrixReal (m + 2) g).submatrix Fin.succ Fin.succ =
        unscaledGoeMatrixReal (m + 1) (splitGoeArray m g).2.2 := by
      ext i j; simp [unscaledGoeMatrixReal_apply, splitGoeArray, Fin.succ_inj, Fin.succ_lt_succ_iff]
    have h00_eq : unscaledGoeMatrixReal (m + 2) g 0 0 = Real.sqrt 2 * (splitGoeArray m g).1 := by
      simp [unscaledGoeMatrixReal_apply, splitGoeArray]
    dsimp only [Function.comp_apply, F, Tfn]; rw [hstep, h00_eq, hv_eq, hsub_eq]
  have hmeas_border := measurable_borderTridiagReal m
  have hmeas_rOf : Measurable (vecL2Norm (𝕜 := ℝ) (m := m + 1)) := measurable_vecL2Norm
  have hmeas_T : Measurable (Function.uncurry Tfn) := by
    have hO₁p : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
        (O₁Of p.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) :=
      measurable_householderOrthogonal.comp measurable_fst
    have hGp : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
        unscaledGoeMatrixReal (m + 1) p.2) :=
      (continuous_unscaledGoeMatrixReal (m + 1)).measurable.comp measurable_snd
    exact (measurable_tridiagConjReal (m + 1)).comp
      (measurable_real_matrix_mul (measurable_real_matrix_mul hO₁p hGp)
        (measurable_real_matrix_transpose hO₁p))
  have hmeas_F : Measurable F :=
    ((measurable_const.mul measurable_fst).prodMk
      (hmeas_rOf.comp (measurable_fst.comp measurable_snd))).prodMk (hmeas_T.comp measurable_snd)
  have hmeas_split : Measurable (splitGoeArray m) :=
    (measurable_pi_apply (0, 0)).prodMk
      ((Measurable.of_eval fun i ↦ measurable_pi_apply (0, i.succ)).prodMk
        (Measurable.of_eval fun p ↦ measurable_pi_apply (p.1.succ, p.2.succ)))
  rw [hfactor, ← Measure.map_map hmeas_border (hmeas_F.comp hmeas_split),
    ← Measure.map_map hmeas_F hmeas_split, map_splitGoeArray m]
  have hfib (v : Fin (m + 1) → ℝ) :
      (gaussianMatrixMeasure (m + 1)).map (Tfn v) =
      (goeTridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2) := by
    have hconj_meas : Measurable (fun g' ↦
        (O₁Of v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * unscaledGoeMatrixReal (m + 1) g' *
          (O₁Of v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) :=
      ((continuous_const.mul (continuous_unscaledGoeMatrixReal (m + 1))).mul
        continuous_const).measurable
    change (gaussianMatrixMeasure (m + 1)).map (tridiagConjReal (m + 1) ∘ fun g' ↦
      (O₁Of v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * unscaledGoeMatrixReal (m + 1) g' *
        (O₁Of v : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ) = _
    rw [← Measure.map_map (measurable_tridiagConjReal (m + 1)) hconj_meas,
      map_unscaledGoeMatrixReal_conj_orthogonal (O₁Of v),
      Measure.map_map (measurable_tridiagConjReal (m + 1))
        (continuous_unscaledGoeMatrixReal (m + 1)).measurable]
    exact hih
  have hinner :
      ((stdRealVecMeasure (m + 1)).prod (gaussianMatrixMeasure (m + 1))).map
        (fun p ↦ (vecL2Norm p.1, Tfn p.1 p.2)) =
      (chiMeasure ((m + 1 : ℕ) : ℝ) 1).prod
        ((goeTridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2)) := by
    have hprob_trid : IsProbabilityMeasure
        ((goeTridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_realTridiagMatrixReal (m + 1)).measurable.aemeasurable).mpr inferInstance
    rw [map_prod_fiber_eq hmeas_rOf hmeas_T hfib, map_vecL2Norm_stdRealVecMeasure (m + 1)]
  have hmeas_reassoc : Measurable (fun q : ℝ × (ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
      ((q.1, q.2.1), q.2.2)) := by fun_prop
  have hmeas_sc0 : Measurable (fun x : ℝ ↦ Real.sqrt 2 * x) := by fun_prop
  have hmeas_inner : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) × Fin (m + 1) → ℝ) ↦
      (vecL2Norm p.1, Tfn p.1 p.2)) := (hmeas_rOf.comp measurable_fst).prodMk hmeas_T
  rw [show F = (fun q : ℝ × (ℝ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦ ((q.1, q.2.1), q.2.2)) ∘
        Prod.map (fun x : ℝ ↦ Real.sqrt 2 * x) (fun p ↦ (vecL2Norm p.1, Tfn p.1 p.2)) from rfl,
    ← Measure.map_map hmeas_reassoc (hmeas_sc0.prodMap hmeas_inner),
    ← Measure.map_prod_map _ _ hmeas_sc0 hmeas_inner, map_sqrt2_gaussianReal, hinner]
  have hprob_chi : IsProbabilityMeasure (chiMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  have hmeas_trid : Measurable (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1 - 1) → ℝ) ↦
      realTridiagMatrixReal (m + 1) p.1 p.2) :=
    (continuous_realTridiagMatrixReal (m + 1)).measurable
  have hmeas_qcons : Measurable
      (fun q : ℝ × ℝ × ((Fin (m + 1) → ℝ) × (Fin (m + 1 - 1) → ℝ)) ↦
        (Fin.cons (α := fun _ ↦ ℝ) q.1 q.2.2.1,
          Fin.cons (α := fun _ : Fin (m + 1) ↦ ℝ) q.2.1 q.2.2.2)) :=
    (measurable_finCons.comp (measurable_fst.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_finCons.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  rw [goeTridiagMeasure_succ_succ m,
    Measure.map_map (continuous_realTridiagMatrixReal (m + 2)).measurable hmeas_qcons,
    show (chiMeasure ((m + 1 : ℕ) : ℝ) 1).prod
        ((goeTridiagMeasure (m + 1)).map (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2)) =
      ((chiMeasure ((m + 1 : ℕ) : ℝ) 1).prod (goeTridiagMeasure (m + 1))).map
        (Prod.map id (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2)) by
      rw [← Measure.map_prod_map _ _ measurable_id hmeas_trid, Measure.map_id],
    show (gaussianReal 0 2).prod
        (((chiMeasure ((m + 1 : ℕ) : ℝ) 1).prod (goeTridiagMeasure (m + 1))).map
          (Prod.map id (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2))) =
      ((gaussianReal 0 2).prod
        ((chiMeasure ((m + 1 : ℕ) : ℝ) 1).prod (goeTridiagMeasure (m + 1)))).map
        (Prod.map id (Prod.map id (fun p ↦ realTridiagMatrixReal (m + 1) p.1 p.2))) by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap hmeas_trid),
        Measure.map_id],
    Measure.map_map hmeas_border hmeas_reassoc,
    Measure.map_map (hmeas_border.comp hmeas_reassoc)
      (measurable_id.prodMap (measurable_id.prodMap hmeas_trid))]
  congr 1; funext ⟨a₀, b₀, a, b⟩
  exact borderTridiagReal_realTridiagMatrixReal m a₀ b₀ a b

/-- **Dumitriu--Edelman tridiagonalization for real `GOE`**: the recursive Householder conjugate
`tridiagConjReal n (unscaledGoeMatrixReal n g)` has the exact distribution of
`realTridiagMatrixReal n a b` under `goeTridiagMeasure n`. -/
private theorem map_tridiagConjReal_unscaledGoeMatrixReal (n : ℕ) (hn : 1 ≤ n) :
    (gaussianMatrixMeasure n).map (fun g ↦ tridiagConjReal n (unscaledGoeMatrixReal n g)) =
      (goeTridiagMeasure n).map (fun p ↦ realTridiagMatrixReal n p.1 p.2) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact map_tridiagConjReal_one
    | succ m => exact map_tridiagConjReal_succ_succ m (ih (Nat.succ_pos m))

/-! ### Eigenvalue pushforwards for GOE and Dumitriu--Edelman `β = 1` tridiagonal matrices -/

private lemma continuous_conjTranspose_mat {n : ℕ} :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ Aᴴ) :=
  continuous_matrix fun i j ↦
    Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

/-- Continuous projection onto the Hermitian subspace, fixing every Hermitian matrix. -/
private def hermPart {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian} :=
  ⟨(((2 : ℝ)⁻¹ : ℝ) : ℂ) • (M + Mᴴ), by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal ((2 : ℝ)⁻¹), Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]⟩

private lemma eigenvalues₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

private lemma hermPart_eq_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (hermPart M).1 = M := by
  ext i j
  have hij := congr_fun (congr_fun hM.eq i) j
  simp only [hermPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hij]
  push_cast; ring

private lemma eigenvalues₀_hermPart {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) :
    (hermPart M).2.eigenvalues₀ = hM.eigenvalues₀ :=
  eigenvalues₀_congr (hermPart M).2 hM (hermPart_eq_self hM)

private lemma measurable_hermEv (n : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (hermPart M).2.eigenvalues₀) := by
  have hcont : Continuous (hermPart (n := n)) :=
    Continuous.subtype_mk
      ((continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℂ ↦
        (((2 : ℝ)⁻¹ : ℝ) : ℂ)).smul (continuous_id.add continuous_conjTranspose_mat)) _
  exact (Matrix.continuous_eigenvalues₀.comp hcont).measurable

private def orthogonalToUnitary {n : ℕ} (O : Matrix.orthogonalGroup (Fin n) ℝ) :
    unitaryGroup (Fin n) ℂ :=
  ⟨(O : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal, by
    rw [Matrix.mem_unitaryGroup_iff']
    have hO : (O : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.2
    ext i j
    have hij := congr_fun (congr_fun hO i) j
    simp only [Matrix.mul_apply, transpose_apply] at hij
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
      map_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hij, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]⟩

private lemma map_ofReal_orthogonal_conj {n : ℕ} (O : Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    ((O : Matrix (Fin n) (Fin n) ℝ) * M * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ).map Complex.ofReal =
      (orthogonalToUnitary O : Matrix (Fin n) (Fin n) ℂ) * M.map Complex.ofReal *
        star (orthogonalToUnitary O : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [orthogonalToUnitary, Matrix.star_eq_conjTranspose, map_apply, Matrix.mul_apply,
    conjTranspose_apply, transpose_apply, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- Joint ordered eigenvalues of `unscaledGoeMatrix N` equal those of `realTridiagMatrix N`
under `goeTridiagMeasure N`. -/
theorem map_eigenvalues₀_unscaledGoeMatrix_eq_tridiag (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g ↦ (isHermitian_unscaledGoeMatrix N g).eigenvalues₀) =
      (goeTridiagMeasure N).map
        (fun p ↦ (isHermitian_realTridiagMatrix N p.1 p.2).eigenvalues₀) := by
  let toC : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℂ := fun M ↦ M.map Complex.ofReal
  let ev := fun M : Matrix (Fin N) (Fin N) ℝ ↦ (hermPart (toC M)).2.eigenvalues₀
  have hmeas_toC : Measurable toC :=
    (continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i))).measurable
  have hmeas_ev : Measurable ev := (measurable_hermEv N).comp hmeas_toC
  have hmeas_g : Measurable (fun g ↦ tridiagConjReal N (unscaledGoeMatrixReal N g)) :=
    (measurable_tridiagConjReal N).comp (continuous_unscaledGoeMatrixReal N).measurable
  have hGoe : (fun g ↦ (isHermitian_unscaledGoeMatrix N g).eigenvalues₀) =
      ev ∘ (fun g ↦ tridiagConjReal N (unscaledGoeMatrixReal N g)) := funext fun g ↦ by
    dsimp only [Function.comp_apply, ev, toC, tridiagConjReal]
    let O := tridiagOrthogonal N (unscaledGoeMatrixReal N g)
    have hconj_eq :
        ((O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeMatrixReal N g *
            (O : Matrix (Fin N) (Fin N) ℝ)ᵀ).map Complex.ofReal =
          (orthogonalToUnitary O : Matrix (Fin N) (Fin N) ℂ) * unscaledGoeMatrix N g *
            star (orthogonalToUnitary O : Matrix (Fin N) (Fin N) ℂ) := by
      rw [map_ofReal_orthogonal_conj, unscaledGoeMatrix_eq_map_real]
    have hU := isHermitian_unitary_conj (orthogonalToUnitary O)
      (isHermitian_unscaledGoeMatrix N g)
    have hT : (((O : Matrix (Fin N) (Fin N) ℝ) * unscaledGoeMatrixReal N g *
        (O : Matrix (Fin N) (Fin N) ℝ)ᵀ).map Complex.ofReal).IsHermitian :=
      hconj_eq ▸ hU
    rw [eigenvalues₀_hermPart hT, eigenvalues₀_congr hT hU hconj_eq]
    exact (eigenvalues₀_unitary_conj (orthogonalToUnitary O)
      (isHermitian_unscaledGoeMatrix N g)).symm
  have hTrid : (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
        (isHermitian_realTridiagMatrix N p.1 p.2).eigenvalues₀) =
      ev ∘ (fun p ↦ realTridiagMatrixReal N p.1 p.2) := funext fun p ↦ by
    dsimp only [Function.comp_apply, ev, toC]
    have hmap : (realTridiagMatrixReal N p.1 p.2).map Complex.ofReal =
        realTridiagMatrix N p.1 p.2 := by ext i j; simp
    have hH : ((realTridiagMatrixReal N p.1 p.2).map Complex.ofReal).IsHermitian :=
      hmap ▸ isHermitian_realTridiagMatrix N p.1 p.2
    rw [eigenvalues₀_hermPart hH]
    exact (eigenvalues₀_congr hH (isHermitian_realTridiagMatrix N p.1 p.2) hmap).symm
  rw [hGoe, hTrid, ← Measure.map_map hmeas_ev hmeas_g,
    ← Measure.map_map hmeas_ev (continuous_realTridiagMatrixReal N).measurable,
    map_tridiagConjReal_unscaledGoeMatrixReal N hN]

/-- Joint ordered eigenvalues of `gaussianEnsemble 1 N` equal `(√N)⁻¹` times those of
`realTridiagMatrix N` under `goeTridiagMeasure N`. -/
theorem map_eigenvalues₀_gaussianEnsemble_one_eq_tridiag (N : ℕ) (hN : 1 ≤ N) :
    (gaussianMatrixMeasure N).map (fun g ↦ (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀) =
      (goeTridiagMeasure N).map (fun p i ↦
        (Real.sqrt N)⁻¹ * (isHermitian_realTridiagMatrix N p.1 p.2).eigenvalues₀ i) := by
  have hpos : (0 : ℝ) < (Real.sqrt N)⁻¹ := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    positivity
  have hscale : (fun g ↦ (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀) =
      (fun v i ↦ (Real.sqrt N)⁻¹ * v i) ∘
        (fun g ↦ (isHermitian_unscaledGoeMatrix N g).eigenvalues₀) := funext fun g ↦ by
    funext i
    have hsmul : gaussianEnsemble 1 N g =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • unscaledGoeMatrix N g := by
      rw [gaussianEnsemble_one_eq_smul_unscaled N g]; ext a b; simp [Complex.real_smul]
    rw [Function.comp_apply, eigenvalues₀_congr (isHermitian_gaussianEnsemble 1 N g)
      ((isHermitian_unscaledGoeMatrix N g).smul (Complex.conj_ofReal _)) hsmul]
    exact Matrix.IsHermitian.eigenvalues₀_smul_of_pos (isHermitian_unscaledGoeMatrix N g) hpos i
  have hmeas_sc : Measurable (fun v : Fin (Fintype.card (Fin N)) → ℝ ↦
      fun i ↦ (Real.sqrt N)⁻¹ * v i) := by fun_prop
  have hmeas_un : Measurable (fun g ↦ (isHermitian_unscaledGoeMatrix N g).eigenvalues₀) := by
    rw [show (fun g ↦ (isHermitian_unscaledGoeMatrix N g).eigenvalues₀) =
        (fun M ↦ (hermPart M).2.eigenvalues₀) ∘ unscaledGoeMatrix N from
      funext fun g ↦ (eigenvalues₀_hermPart (isHermitian_unscaledGoeMatrix N g)).symm]
    exact (measurable_hermEv N).comp (continuous_unscaledGoeMatrix N).measurable
  have hmeas_tr : Measurable (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
      (isHermitian_realTridiagMatrix N p.1 p.2).eigenvalues₀) := by
    rw [show (fun p : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
          (isHermitian_realTridiagMatrix N p.1 p.2).eigenvalues₀) =
        (fun M ↦ (hermPart M).2.eigenvalues₀) ∘ (fun p ↦ realTridiagMatrix N p.1 p.2) from
      funext fun p ↦ (eigenvalues₀_hermPart (isHermitian_realTridiagMatrix N p.1 p.2)).symm]
    exact (measurable_hermEv N).comp (continuous_realTridiagMatrix N).measurable
  rw [hscale, ← Measure.map_map hmeas_sc hmeas_un,
    map_eigenvalues₀_unscaledGoeMatrix_eq_tridiag N hN, Measure.map_map hmeas_sc hmeas_tr]
  congr 1

end ProbabilityTheory
