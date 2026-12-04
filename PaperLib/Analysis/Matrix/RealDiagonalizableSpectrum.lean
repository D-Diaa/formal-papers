module

public import PaperLib.Analysis.Matrix.SimilarityNorm
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.Algebra.Algebra.Spectrum.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Real Diagonalizable Matrices with Bounded Spectrum

This module develops spectral and similarity-invariance properties of finite-dimensional real
matrices that are diagonalizable over `ℝ` with all eigenvalues lying in a prescribed closed real
interval `[a, b]` or symmetric interval `[-ρ, ρ]`.

## Main definitions

- `Matrix.HasRealSpectrumIn`: predicate asserting that a real square matrix `A` is similar over `ℝ`
  to a real diagonal matrix whose diagonal entries all lie in `[a, b]`.
- `Matrix.IsRealDiagSpectrumIn`: specialization of `Matrix.HasRealSpectrumIn` to the symmetric
  interval `[-ρ, ρ]`.

## Main results

- `Matrix.spectrum_eq_range_of_conj_diagonal`: the real spectrum of a matrix similar over `ℝ` to
  `diagonal d` equals `Set.range d`.
- `Matrix.hasRealSpectrumIn_iff_spectrum_subset` and
  `Matrix.isRealDiagSpectrumIn_iff_spectrum_subset`: intrinsic characterization in terms of
  `Matrix.IsRealDiagonalizable` and `spectrum ℝ A`.
- `Matrix.HasRealSpectrumIn.conj`, `Matrix.IsRealDiagSpectrumIn.conj`,
  `Matrix.HasRealSpectrumIn.transpose`, `Matrix.IsRealDiagSpectrumIn.transpose`, and
  `Matrix.IsRealDiagSpectrumIn.isSchurStable`: invariance under real similarity and transposition,
  and discrete-time Schur stability when `ρ < 1`.
- `Matrix.markovParam_conj`, `Matrix.markovParam_diagonal`,
  `Matrix.markovParam_eq_sum_of_conj_diagonal`, and
  `Matrix.exists_conj_diagonal_ones_of_ne_zero`: similarity invariance and diagonal modal reduction
  of single-input single-output Markov parameters.
- `Matrix.isRealDiagSpectrumIn_witnesses_fin_two`: non-degenerate positive and negative witnesses
  in dimension two.

All results are proved under standard Lean axioms.
-/

public section

namespace Matrix

open Filter Topology

section RealSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `A` has real diagonalizable spectrum in `[a, b]` if it is similar over
`ℝ` to `diagonal d` with `d j ∈ [a, b]` for every index `j`. -/
@[expose]
def HasRealSpectrumIn (A : Matrix n n ℝ) (a b : ℝ) : Prop :=
  ∃ (V : Matrix n n ℝ) (d : n → ℝ),
    IsUnit V.det ∧ V⁻¹ * A * V = diagonal d ∧ ∀ j, d j ∈ Set.Icc a b

/-- Definitional unfolding of `Matrix.HasRealSpectrumIn`. -/
theorem hasRealSpectrumIn_def (A : Matrix n n ℝ) (a b : ℝ) :
    HasRealSpectrumIn A a b =
      ∃ (V : Matrix n n ℝ) (d : n → ℝ),
        IsUnit V.det ∧ V⁻¹ * A * V = diagonal d ∧ ∀ j, d j ∈ Set.Icc a b :=
  rfl

/-- Characterization of `Matrix.HasRealSpectrumIn` in terms of an invertible real eigenbasis. -/
@[simp, grind =]
lemma hasRealSpectrumIn_iff (A : Matrix n n ℝ) (a b : ℝ) :
    HasRealSpectrumIn A a b ↔
      ∃ (V : Matrix n n ℝ) (d : n → ℝ),
        IsUnit V.det ∧ V⁻¹ * A * V = diagonal d ∧ ∀ j, a ≤ d j ∧ d j ≤ b := by
  simp [HasRealSpectrumIn]

/-- A matrix satisfying `HasRealSpectrumIn A a b` is real diagonalizable. -/
theorem HasRealSpectrumIn.isRealDiagonalizable {A : Matrix n n ℝ} {a b : ℝ}
    (hA : HasRealSpectrumIn A a b) : A.IsRealDiagonalizable := by
  rcases hA with ⟨V, d, hV, hdiag, _⟩
  exact (isRealDiagonalizable_iff A).mpr ⟨V, d, hV, hdiag⟩

/-- Monotonicity of `Matrix.HasRealSpectrumIn` with respect to interval inclusion. -/
theorem HasRealSpectrumIn.mono {A : Matrix n n ℝ} {a b a' b' : ℝ}
    (hA : HasRealSpectrumIn A a b) (ha : a' ≤ a) (hb : b ≤ b') :
    HasRealSpectrumIn A a' b' := by
  rcases hA with ⟨V, d, hV, hdiag, hd⟩
  exact ⟨V, d, hV, hdiag, fun j ↦ ⟨ha.trans (hd j).1, (hd j).2.trans hb⟩⟩

/-- A real square matrix `A` has real diagonalizable spectrum in `[-ρ, ρ]`. -/
@[expose]
def IsRealDiagSpectrumIn (A : Matrix n n ℝ) (ρ : ℝ) : Prop :=
  HasRealSpectrumIn A (-ρ) ρ

/-- Definitional unfolding of `Matrix.IsRealDiagSpectrumIn`. -/
theorem isRealDiagSpectrumIn_def (A : Matrix n n ℝ) (ρ : ℝ) :
    IsRealDiagSpectrumIn A ρ = HasRealSpectrumIn A (-ρ) ρ :=
  rfl

/-- Characterization of `Matrix.IsRealDiagSpectrumIn` via an invertible real eigenbasis. -/
@[simp, grind =]
lemma isRealDiagSpectrumIn_iff (A : Matrix n n ℝ) (ρ : ℝ) :
    IsRealDiagSpectrumIn A ρ ↔
      ∃ (V : Matrix n n ℝ) (d : n → ℝ),
        IsUnit V.det ∧ V⁻¹ * A * V = diagonal d ∧ ∀ j, -ρ ≤ d j ∧ d j ≤ ρ := by
  simp [IsRealDiagSpectrumIn]

/-- A matrix satisfying `IsRealDiagSpectrumIn A ρ` is real diagonalizable. -/
theorem IsRealDiagSpectrumIn.isRealDiagonalizable {A : Matrix n n ℝ} {ρ : ℝ}
    (hA : IsRealDiagSpectrumIn A ρ) : A.IsRealDiagonalizable :=
  HasRealSpectrumIn.isRealDiagonalizable hA

/-- Monotonicity of `Matrix.IsRealDiagSpectrumIn` in the spectral radius bound `ρ`. -/
theorem IsRealDiagSpectrumIn.mono {A : Matrix n n ℝ} {ρ ρ' : ℝ}
    (hA : IsRealDiagSpectrumIn A ρ) (hρ : ρ ≤ ρ') : IsRealDiagSpectrumIn A ρ' :=
  HasRealSpectrumIn.mono hA (neg_le_neg hρ) hρ

private theorem conj_pow {A V : Matrix n n ℝ} (hV : IsUnit V.det) (m : ℕ) :
    (V⁻¹ * A * V) ^ m = V⁻¹ * A ^ m * V := by
  induction m with
  | zero =>
    simp [Matrix.nonsing_inv_mul _ hV]
  | succ m ih =>
    calc
      (V⁻¹ * A * V) ^ (m + 1) = (V⁻¹ * A * V) ^ m * (V⁻¹ * A * V) := pow_succ _ m
      _ = (V⁻¹ * A ^ m * V) * (V⁻¹ * A * V) := by rw [ih]
      _ = V⁻¹ * A ^ m * (V * V⁻¹) * A * V := by simp only [Matrix.mul_assoc]
      _ = V⁻¹ * (A ^ m * A) * V := by
        rw [Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = V⁻¹ * A ^ (m + 1) * V := by rw [pow_succ]

/-- The real spectrum of a matrix similar over `ℝ` to `diagonal d` equals `Set.range d`. -/
theorem spectrum_eq_range_of_conj_diagonal {A V : Matrix n n ℝ} {d : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal d) :
    spectrum ℝ A = Set.range d := by
  ext μ
  have hconj :
      V⁻¹ * (algebraMap ℝ (Matrix n n ℝ) μ - A) * V = diagonal (fun j ↦ μ - d j) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag]
    have hscal : V⁻¹ * algebraMap ℝ (Matrix n n ℝ) μ * V = diagonal (fun _ ↦ μ) := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hV, Matrix.smul_eq_diagonal_mul, Matrix.mul_one]
    rw [hscal]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hunit :
      IsUnit (algebraMap ℝ (Matrix n n ℝ) μ - A) ↔ IsUnit (diagonal (fun j ↦ μ - d j)) := by
    rw [← hconj]
    have hVu : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV
    have hVinvu : IsUnit V⁻¹ :=
      (Matrix.isUnit_iff_isUnit_det V⁻¹).mpr (Matrix.isUnit_nonsing_inv_det V hV)
    constructor
    · intro h
      exact (hVinvu.mul h).mul hVu
    · intro h
      have h1 : IsUnit (V * (V⁻¹ * (algebraMap ℝ (Matrix n n ℝ) μ - A) * V) * V⁻¹) :=
        (hVu.mul h).mul hVinvu
      have h2 :
          V * (V⁻¹ * (algebraMap ℝ (Matrix n n ℝ) μ - A) * V) * V⁻¹ =
            algebraMap ℝ (Matrix n n ℝ) μ - A := by
        calc
          V * (V⁻¹ * (algebraMap ℝ (Matrix n n ℝ) μ - A) * V) * V⁻¹
              = (V * V⁻¹) * (algebraMap ℝ (Matrix n n ℝ) μ - A) * (V * V⁻¹) := by
                  simp only [Matrix.mul_assoc]
          _ = algebraMap ℝ (Matrix n n ℝ) μ - A := by
                rw [Matrix.mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.mul_one]
      rwa [h2] at h1
  rw [spectrum.mem_iff, hunit, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero, sub_ne_zero, not_forall, not_not, Set.mem_range]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.symm⟩

/-- Intrinsic spectral characterization of `Matrix.HasRealSpectrumIn`. -/
theorem hasRealSpectrumIn_iff_spectrum_subset (A : Matrix n n ℝ) (a b : ℝ) :
    HasRealSpectrumIn A a b ↔
      A.IsRealDiagonalizable ∧ ∀ μ ∈ spectrum ℝ A, μ ∈ Set.Icc a b := by
  constructor
  · intro hA
    refine ⟨hA.isRealDiagonalizable, ?_⟩
    rcases hA with ⟨V, d, hV, hdiag, hd⟩
    rw [spectrum_eq_range_of_conj_diagonal hV hdiag]
    rintro _ ⟨j, rfl⟩
    exact hd j
  · rintro ⟨hdiag_ex, hspec⟩
    rcases (isRealDiagonalizable_iff A).mp hdiag_ex with ⟨V, d, hV, hdiag⟩
    refine ⟨V, d, hV, hdiag, fun j ↦ hspec (d j) ?_⟩
    rw [spectrum_eq_range_of_conj_diagonal hV hdiag]
    exact ⟨j, rfl⟩

/-- Intrinsic spectral characterization of `Matrix.IsRealDiagSpectrumIn`. -/
theorem isRealDiagSpectrumIn_iff_spectrum_subset (A : Matrix n n ℝ) (ρ : ℝ) :
    IsRealDiagSpectrumIn A ρ ↔
      A.IsRealDiagonalizable ∧ ∀ μ ∈ spectrum ℝ A, μ ∈ Set.Icc (-ρ) ρ :=
  hasRealSpectrumIn_iff_spectrum_subset A (-ρ) ρ

/-- A real diagonal matrix has real spectrum in `[a, b]` iff all diagonal entries lie in `[a, b]`.
-/
theorem hasRealSpectrumIn_diagonal_iff (d : n → ℝ) (a b : ℝ) :
    HasRealSpectrumIn (diagonal d) a b ↔ ∀ j, d j ∈ Set.Icc a b := by
  rw [hasRealSpectrumIn_iff_spectrum_subset]
  have hspec : spectrum ℝ (diagonal d) = Set.range d :=
    spectrum_eq_range_of_conj_diagonal (V := 1) (by simp) (by simp)
  rw [hspec]
  constructor
  · rintro ⟨_, h⟩ j
    exact h (d j) ⟨j, rfl⟩
  · intro hd
    refine ⟨isRealDiagonalizable_diagonal d, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hd j

/-- A real diagonal matrix has real spectrum in `[-ρ, ρ]` iff all diagonal entries lie in
`[-ρ, ρ]`. -/
theorem isRealDiagSpectrumIn_diagonal_iff (d : n → ℝ) (ρ : ℝ) :
    IsRealDiagSpectrumIn (diagonal d) ρ ↔ ∀ j, d j ∈ Set.Icc (-ρ) ρ :=
  hasRealSpectrumIn_diagonal_iff d (-ρ) ρ

/-- Invariance of `Matrix.HasRealSpectrumIn` under similarity by an invertible real matrix. -/
theorem HasRealSpectrumIn.conj {A W : Matrix n n ℝ} {a b : ℝ}
    (hA : HasRealSpectrumIn A a b) (hW : IsUnit W.det) :
    HasRealSpectrumIn (W⁻¹ * A * W) a b := by
  rcases hA with ⟨V, d, hV, hdiag, hd⟩
  have hu_det : IsUnit (W⁻¹ * V).det := by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det W hW).mul hV
  have hu_inv : (W⁻¹ * V)⁻¹ = V⁻¹ * W := by
    apply Matrix.inv_eq_left_inv
    calc
      (V⁻¹ * W) * (W⁻¹ * V) = V⁻¹ * (W * W⁻¹) * V := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hW, Matrix.mul_one, Matrix.nonsing_inv_mul _ hV]
  refine ⟨W⁻¹ * V, d, hu_det, ?_, hd⟩
  rw [hu_inv]
  calc
    V⁻¹ * W * (W⁻¹ * A * W) * (W⁻¹ * V) =
        V⁻¹ * (W * W⁻¹) * A * (W * W⁻¹) * V := by simp [Matrix.mul_assoc]
    _ = V⁻¹ * A * V := by
      rw [Matrix.mul_nonsing_inv _ hW, Matrix.mul_one, Matrix.mul_one]
    _ = diagonal d := hdiag

/-- Invariance of `Matrix.IsRealDiagSpectrumIn` under similarity by an invertible real matrix. -/
theorem IsRealDiagSpectrumIn.conj {A W : Matrix n n ℝ} {ρ : ℝ}
    (hA : IsRealDiagSpectrumIn A ρ) (hW : IsUnit W.det) :
    IsRealDiagSpectrumIn (W⁻¹ * A * W) ρ :=
  HasRealSpectrumIn.conj hA hW

/-- Invariance of `Matrix.HasRealSpectrumIn` under matrix transposition. -/
theorem HasRealSpectrumIn.transpose {A : Matrix n n ℝ} {a b : ℝ}
    (hA : HasRealSpectrumIn A a b) : HasRealSpectrumIn Aᵀ a b := by
  rcases hA with ⟨V, d, hV, hdiag, hd⟩
  have hVinv_det : IsUnit (V⁻¹).det := by
    rw [Matrix.det_nonsing_inv]
    exact hV.ringInverse
  have hW_det : IsUnit (V⁻¹)ᵀ.det := by
    simpa [Matrix.det_transpose] using hVinv_det
  have hW_inv : ((V⁻¹)ᵀ)⁻¹ = Vᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hV, Matrix.transpose_one]
  refine ⟨(V⁻¹)ᵀ, d, hW_det, ?_, hd⟩
  rw [hW_inv]
  have htr := congrArg Matrix.transpose hdiag
  simpa [Matrix.transpose_mul, Matrix.mul_assoc] using htr

/-- Invariance of `Matrix.IsRealDiagSpectrumIn` under matrix transposition. -/
theorem IsRealDiagSpectrumIn.transpose {A : Matrix n n ℝ} {ρ : ℝ}
    (hA : IsRealDiagSpectrumIn A ρ) : IsRealDiagSpectrumIn Aᵀ ρ :=
  HasRealSpectrumIn.transpose hA

/-- A real diagonalizable matrix with spectrum in `[-ρ, ρ]` and `ρ < 1` is Schur stable. -/
theorem IsRealDiagSpectrumIn.isSchurStable {A : Matrix n n ℝ} {ρ : ℝ}
    (hρ1 : ρ < 1) (hA : IsRealDiagSpectrumIn A ρ) : A.IsSchurStable := by
  rcases hA with ⟨V, d, hV, hdiag, hd⟩
  have hA_eq : A = V * diagonal d * V⁻¹ := by
    calc
      A = (V * V⁻¹) * A * (V * V⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.mul_one]
      _ = V * (V⁻¹ * A * V) * V⁻¹ := by simp [Matrix.mul_assoc]
      _ = V * diagonal d * V⁻¹ := by rw [hdiag]
  have hpow : ∀ k : ℕ, A ^ k = V * diagonal (fun j ↦ d j ^ k) * V⁻¹ := by
    intro k
    have hVinv : IsUnit (V⁻¹).det := Matrix.isUnit_nonsing_inv_det V hV
    have hVinv_inv : (V⁻¹)⁻¹ = V := Matrix.nonsing_inv_nonsing_inv V hV
    have hstep := conj_pow (A := diagonal d) hVinv k
    rw [hVinv_inv] at hstep
    rw [hA_eq, hstep, Matrix.diagonal_pow]
    rfl
  have hdiag_tendsto :
      Tendsto (fun k : ℕ ↦ diagonal (fun j ↦ d j ^ k)) atTop (𝓝 (0 : Matrix n n ℝ)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have habs : |d i| < 1 := (abs_le.mpr (hd i)).trans_lt hρ1
      simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    · simp [hij]
  rw [isSchurStable_iff]
  have hmul :
      Tendsto (fun k : ℕ ↦ V * diagonal (fun j ↦ d j ^ k) * V⁻¹) atTop
        (𝓝 (V * (0 : Matrix n n ℝ) * V⁻¹)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto.comp
      hdiag_tendsto
  simpa [hpow] using hmul

end RealSpectrum

section MarkovParams

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Similarity invariance of SISO Markov parameters under an invertible real state change of
coordinates. -/
theorem markovParam_conj (A : Matrix n n ℝ) (b c : n → ℝ) {V : Matrix n n ℝ}
    (hV : IsUnit V.det) (m : ℕ) :
    markovParam (V⁻¹ * A * V) (V⁻¹ *ᵥ b) (Vᵀ *ᵥ c) m = markovParam A b c m := by
  rw [markovParam_def, markovParam_def, conj_pow hV m]
  have hvec : (V⁻¹ * A ^ m * V) *ᵥ (V⁻¹ *ᵥ b) = V⁻¹ *ᵥ ((A ^ m) *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hvec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]

/-- Diagonal modal expansion of the SISO Markov parameters for a diagonal state matrix. -/
theorem markovParam_diagonal (d b c : n → ℝ) (m : ℕ) :
    markovParam (diagonal d) b c m = ∑ j : n, (c j * b j) * d j ^ m := by
  rw [markovParam_def, Matrix.diagonal_pow]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.pow_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Diagonal modal expansion of the SISO Markov parameters when the input vector is all ones. -/
theorem markovParam_diagonal_ones (d c : n → ℝ) (m : ℕ) :
    markovParam (diagonal d) (fun _ ↦ 1) c m = ∑ j : n, c j * d j ^ m := by
  simp [markovParam_diagonal]

/-- Modal expansion of the SISO Markov parameters for a matrix diagonalized by `V`. -/
theorem markovParam_eq_sum_of_conj_diagonal {A V : Matrix n n ℝ} {d b c : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal d) (m : ℕ) :
    markovParam A b c m = ∑ j : n, ((Vᵀ *ᵥ c) j * (V⁻¹ *ᵥ b) j) * d j ^ m := by
  rw [← markovParam_conj A b c hV m, hdiag, markovParam_diagonal]

/-- Reduction of SISO Markov parameters of a real diagonalizable system to a diagonal realization
with unit input vector. -/
theorem markovParam_eq_diagonal_ones_of_conj_diagonal {A V : Matrix n n ℝ} {d b c : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal d) (m : ℕ) :
    markovParam A b c m =
      markovParam (diagonal d) (fun _ ↦ 1) (fun j ↦ (Vᵀ *ᵥ c) j * (V⁻¹ *ᵥ b) j) m := by
  rw [markovParam_eq_sum_of_conj_diagonal hV hdiag m, markovParam_diagonal_ones]

/-- When all modal input entries `(V⁻¹ *ᵥ b) j` are nonzero, rescaling the eigenbasis columns
produces an invertible similarity matrix `W` that diagonalizes `A` while normalizing the input
vector to `fun _ ↦ 1`. -/
theorem exists_conj_diagonal_ones_of_ne_zero {A V : Matrix n n ℝ} {d b c : n → ℝ}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = diagonal d) (hb : ∀ j, (V⁻¹ *ᵥ b) j ≠ 0) :
    ∃ W : Matrix n n ℝ,
      IsUnit W.det ∧
      W⁻¹ * A * W = diagonal d ∧
      W⁻¹ *ᵥ b = (fun _ ↦ 1) ∧
      Wᵀ *ᵥ c = (fun j ↦ (Vᵀ *ᵥ c) j * (V⁻¹ *ᵥ b) j) := by
  let β : n → ℝ := V⁻¹ *ᵥ b
  have hβ : ∀ j, β j ≠ 0 := hb
  let D : Matrix n n ℝ := diagonal β
  let Dinv : Matrix n n ℝ := diagonal (fun j ↦ (β j)⁻¹)
  have hD_det : IsUnit D.det :=
    (Matrix.isUnit_iff_isUnit_det D).mp
      (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ (hβ j).isUnit))
  have hDinv_mul : Dinv * D = 1 := by
    simp only [Dinv, D, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq]
      exact inv_mul_cancel₀ (hβ i)
    · simp [hij]
  let W : Matrix n n ℝ := V * D
  have hW_det : IsUnit W.det := by
    rw [Matrix.det_mul]
    exact hV.mul hD_det
  have hW_inv : W⁻¹ = Dinv * V⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc
      (Dinv * V⁻¹) * (V * D) = Dinv * (V⁻¹ * V) * D := by simp [Matrix.mul_assoc]
      _ = Dinv * D := by rw [Matrix.nonsing_inv_mul _ hV, Matrix.mul_one]
      _ = 1 := hDinv_mul
  refine ⟨W, hW_det, ?_, ?_, ?_⟩
  · rw [hW_inv]
    calc
      Dinv * V⁻¹ * A * (V * D) = Dinv * (V⁻¹ * A * V) * D := by simp [Matrix.mul_assoc]
      _ = Dinv * diagonal d * D := by rw [hdiag]
      _ = diagonal d := by
        simp only [Dinv, D, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq]
          rw [mul_comm (β i)⁻¹ (d i), mul_assoc, inv_mul_cancel₀ (hβ i), mul_one]
        · simp [hij]
  · rw [hW_inv, ← Matrix.mulVec_mulVec]
    ext j
    simp only [Dinv, Matrix.mulVec_diagonal]
    exact inv_mul_cancel₀ (hβ j)
  · ext j
    simp [W, D, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      mul_comm, β]

end MarkovParams

section Witnesses

/-- Non-degenerate two-dimensional positive and negative witnesses for
`Matrix.IsRealDiagSpectrumIn`: a non-diagonal upper-triangular matrix with eigenvalues `1/2` and
`-1/3` lies in `IsRealDiagSpectrumIn · (1 / 2)` and is Schur stable, whereas the nilpotent Jordan
block `jordanBlockTwo 0` and `diagonal ![2, 0]` do not lie in `IsRealDiagSpectrumIn · 1`. -/
theorem isRealDiagSpectrumIn_witnesses_fin_two :
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := V * diagonal ![(1 / 2 : ℝ), -(1 / 3 : ℝ)] * V⁻¹
    Nontrivial (Fin 2) ∧
      A 0 1 ≠ 0 ∧
      IsRealDiagSpectrumIn A (1 / 2) ∧
      A.IsSchurStable ∧
      ¬ IsRealDiagSpectrumIn (jordanBlockTwo 0) 1 ∧
      ¬ IsRealDiagSpectrumIn (diagonal ![(2 : ℝ), 0]) 1 := by
  dsimp only
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let d : Fin 2 → ℝ := ![(1 / 2 : ℝ), -(1 / 3 : ℝ)]
  have hV_det : V.det = 1 := by
    simp [V, Matrix.det_fin_two]
  have hV_unit : IsUnit V.det := by
    rw [hV_det]
    exact isUnit_one
  have hV_inv : V⁻¹ = !![(1 : ℝ), -1; 0, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V]
  have hdiag : V⁻¹ * (V * diagonal d * V⁻¹) * V = diagonal d := by
    calc
      V⁻¹ * (V * diagonal d * V⁻¹) * V = (V⁻¹ * V) * diagonal d * (V⁻¹ * V) := by
        simp [Matrix.mul_assoc]
      _ = diagonal d := by
        rw [Matrix.nonsing_inv_mul _ hV_unit, Matrix.one_mul, Matrix.mul_one]
  have hA_spec : IsRealDiagSpectrumIn (V * diagonal d * V⁻¹) (1 / 2) := by
    refine ⟨V, d, hV_unit, hdiag, fun j ↦ ?_⟩
    fin_cases j <;> constructor <;> norm_num [d]
  have hA_off : (V * diagonal d * V⁻¹) 0 1 ≠ 0 := by
    rw [hV_inv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    norm_num [V, d]
  have hA_schur : (V * diagonal d * V⁻¹).IsSchurStable :=
    hA_spec.isSchurStable (by norm_num)
  have hJ_not : ¬ IsRealDiagSpectrumIn (jordanBlockTwo 0) 1 := fun h ↦
    not_isRealDiagonalizable_jordanBlockTwo 0 h.isRealDiagonalizable
  have hD_not : ¬ IsRealDiagSpectrumIn (diagonal ![(2 : ℝ), 0]) 1 := by
    rw [isRealDiagSpectrumIn_diagonal_iff]
    intro h
    have h0 := (h 0).2
    norm_num at h0
  exact ⟨inferInstance, hA_off, hA_spec, hA_schur, hJ_not, hD_not⟩

end Witnesses

end Matrix

end
