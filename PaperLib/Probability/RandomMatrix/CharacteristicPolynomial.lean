module

public import PaperLib.Analysis.Complex.PolynomialPotential
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Spectral Empirical Measures, Linear Statistics, and Log-Determinant Identities

This module develops spectral measures and linear statistics for complex square matrices on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

1. **Spectral empirical and counting measures (`Matrix.spectralEmpiricalMeasure`,
   `Matrix.spectralCountingMeasure`)**:
   packages `Polynomial.polyEmpiricalMeasure n M.charpoly` as a `ProbabilityMeasure ℂ` and
   its rescaling `n • (spectralEmpiricalMeasure n M : Measure ℂ)` as a finite counting measure
   of total mass `n`, together with Borel measurability in the matrix entries.
2. **Spectral linear statistics (`Matrix.spectralLinearStat`)**:
   the eigenvalue sum `∑ i : Fin n, f (Polynomial.polyRoots n M.charpoly i)`, its linearity
   properties, identification with the multiset sum over `M.charpoly.roots`, integration
   against `spectralCountingMeasure` and `spectralEmpiricalMeasure` for arbitrary `f : ℂ → ℝ`,
   and measurability in `M`.
3. **Characteristic polynomial evaluation and guarded log-determinant identity**:
   connects `M.charpoly.eval z = (z • 1 - M).det = ∏ i, (z - λ_i)` and derives
   `log ‖(z • 1 - M).det‖ = ∑ i, log ‖λ_i - z‖` under the nonvanishing guard
   `(z • 1 - M).det ≠ 0`, together with `log ‖(A * B⁻¹).det‖ = log ‖A.det‖ - log ‖B.det‖`.
4. **Concrete `2 × 2` spectral witness (`Matrix.exists_fin_two_spectral_witness`)**:
   instantiates all constructions on the `2 × 2` diagonal matrix with entries `1` and `2`.

## Main declarations

* `Matrix.spectralEmpiricalMeasure`, `Matrix.spectralEmpiricalMeasure_def`,
  `Matrix.spectralEmpiricalMeasure_apply`, `Matrix.spectralEmpiricalMeasure_toMeasure`,
  `Matrix.measurable_spectralEmpiricalMeasure`: empirical spectral probability measure of a
  complex `n × n` matrix and its measurability.
* `Matrix.spectralCountingMeasure`, `Matrix.spectralCountingMeasure_def`,
  `Matrix.spectralCountingMeasure_apply`, `Matrix.spectralCountingMeasure_eq_sum_dirac`,
  `Matrix.spectralCountingMeasure_univ`, `Matrix.isFiniteMeasure_spectralCountingMeasure`:
  spectral counting measure of mass `n`.
* `Matrix.spectralLinearStat`, `Matrix.spectralLinearStat_def`,
  `Matrix.spectralLinearStat_apply`, `Matrix.spectralLinearStat_add`,
  `Matrix.spectralLinearStat_sub`, `Matrix.spectralLinearStat_smul`,
  `Matrix.spectralLinearStat_const`, `Matrix.spectralLinearStat_zero`,
  `Matrix.spectralLinearStat_eq_roots_sum`,
  `Matrix.spectralLinearStat_eq_integral_spectralCountingMeasure`,
  `Matrix.spectralLinearStat_eq_n_mul_integral_spectralEmpiricalMeasure`,
  `Matrix.measurable_spectralLinearStat`: spectral linear statistics and integral identities.
* `Matrix.charpoly_natDegree`, `Matrix.charpoly_ne_zero`, `Matrix.charpoly_coeff_self`,
  `Matrix.charpoly_eval_eq_det`, `Matrix.charpoly_eval_eq_prod_polyRoots`,
  `Matrix.log_norm_det_sub_eq_spectralLinearStat`, `Matrix.log_norm_det_mul_inv`:
  characteristic polynomial degree/evaluation and guarded logarithmic determinant identities.
* `Matrix.exists_fin_two_spectral_witness`: explicit `2 × 2` spectral witness.
-/

public section

open MeasureTheory Polynomial
open scoped BigOperators ENNReal NNReal

namespace Matrix

/-! ### 1. Characteristic Polynomial Basics and Measurability -/

section CharpolyBasics

/-- The characteristic polynomial of an `n × n` complex matrix has natural degree `n`. -/
theorem charpoly_natDegree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly.natDegree = n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- The characteristic polynomial of an `n × n` complex matrix is nonzero. -/
theorem charpoly_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : M.charpoly ≠ 0 :=
  (Matrix.charpoly_monic M).ne_zero

/-- The degree-`n` coefficient of the characteristic polynomial of an `n × n` complex matrix
equals `1`. -/
theorem charpoly_coeff_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly.coeff n = 1 := by
  have h := (Matrix.charpoly_monic M).leadingCoeff
  rwa [Polynomial.leadingCoeff, charpoly_natDegree M] at h

private lemma measurable_charmatrix_coeff {n : ℕ} (i j : Fin n) (k : ℕ) :
    Measurable fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M.charmatrix i j).coeff k := by
  by_cases hij : i = j
  · subst hij
    have hcoeff : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M.charmatrix i i).coeff k) =
        fun M ↦ (X : ℂ[X]).coeff k - (C (M i i)).coeff k := by
      funext M
      rw [Matrix.charmatrix_apply_eq, Polynomial.coeff_sub]
    rw [hcoeff]
    refine measurable_const.sub ?_
    rw [show (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (C (M i i)).coeff k) =
        fun M ↦ if k = 0 then M i i else 0 by
      funext M
      rw [Polynomial.coeff_C]]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact Matrix.measurable_apply
    · simp only [hk, ↓reduceIte]
      exact measurable_const
  · have hcoeff : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M.charmatrix i j).coeff k) =
        fun M ↦ -(C (M i j)).coeff k := by
      funext M
      rw [Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.coeff_neg]
    rw [hcoeff]
    refine Measurable.neg ?_
    rw [show (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (C (M i j)).coeff k) =
        fun M ↦ if k = 0 then M i j else 0 by
      funext M
      rw [Polynomial.coeff_C]]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      exact Matrix.measurable_apply
    · simp only [hk, ↓reduceIte]
      exact measurable_const

private lemma measurable_finset_prod_coeff {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℂ[X])
    (hf : ∀ i ∈ s, ∀ k : ℕ, Measurable fun ω ↦ (f i ω).coeff k) :
    ∀ k : ℕ, Measurable fun ω ↦ (∏ i ∈ s, f i ω).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    exact measurable_const
  | @insert a s ha ih =>
    intro k
    have hmul : (fun ω ↦ (∏ i ∈ insert a s, f i ω).coeff k) =
        fun ω ↦ ∑ xy ∈ Finset.antidiagonal k,
          (f a ω).coeff xy.1 * (∏ i ∈ s, f i ω).coeff xy.2 := by
      funext ω
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hmul]
    refine Finset.measurable_sum _ fun xy _ ↦ ?_
    exact (hf a (Finset.mem_insert_self a s) xy.1).mul
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) xy.2)

private lemma measurable_charpoly_coeff (n k : ℕ) :
    Measurable fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.charpoly.coeff k := by
  have hdet : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.charpoly.coeff k) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ i : Fin n, Matrix.charmatrix M (σ i) i).coeff k := by
    funext M
    rw [Matrix.charpoly, Matrix.det_apply', ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_intCast_mul]
  rw [hdet]
  refine Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ?_
  exact measurable_finset_prod_coeff Finset.univ (fun i M ↦ Matrix.charmatrix M (σ i) i)
    (fun i _ m ↦ measurable_charmatrix_coeff (σ i) i m) k

private lemma charpoly_eq_sum_coeffs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly =
      ∑ i : Fin (n + 1), Polynomial.C (M.charpoly.coeff i.val) * Polynomial.X ^ (i : ℕ) := by
  have hlt : M.charpoly.natDegree < n + 1 := by
    rw [charpoly_natDegree M]
    omega
  nth_rw 1 [Polynomial.as_sum_range' M.charpoly (n + 1) hlt]
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The ordered lexicographic eigenvalue tuple `Polynomial.polyRoots n M.charpoly` depends
Borel-measurably on the complex matrix `M`. -/
@[fun_prop]
theorem measurable_polyRoots_charpoly (n : ℕ) :
    Measurable fun M : Matrix (Fin n) (Fin n) ℂ ↦ Polynomial.polyRoots n M.charpoly := by
  have heq : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Polynomial.polyRoots n M.charpoly) =
      fun M ↦ Polynomial.polyRoots n
        (∑ i : Fin (n + 1),
          Polynomial.C (M.charpoly.coeff i.val) * Polynomial.X ^ (i : ℕ)) := by
    funext M
    rw [← charpoly_eq_sum_coeffs M]
  rw [heq]
  exact Polynomial.measurable_polyRoots_of_coeffs n
    (measurable_pi_iff.mpr fun i ↦ measurable_charpoly_coeff n i.val)

end CharpolyBasics

/-! ### 2. Spectral Empirical Measure and Counting Measure -/

section SpectralMeasures

/-- The empirical spectral probability measure `n⁻¹ ∑ i, δ_{λ_i}` of an `n × n` complex matrix
`M` (for `n ≠ 0`), assigning mass `1 / n` to each characteristic root counted with algebraic
multiplicity. -/
noncomputable def spectralEmpiricalMeasure (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) :
    ProbabilityMeasure ℂ :=
  Polynomial.polyEmpiricalMeasure n M.charpoly

/-- Definitional unfolding of `Matrix.spectralEmpiricalMeasure`. -/
theorem spectralEmpiricalMeasure_def (n : ℕ) [NeZero n] :
    spectralEmpiricalMeasure n =
      fun M : Matrix (Fin n) (Fin n) ℂ ↦ Polynomial.polyEmpiricalMeasure n M.charpoly := by
  rfl

/-- The underlying measure of `Matrix.spectralEmpiricalMeasure n M` as a uniform average of
Dirac masses at the ordered characteristic roots. -/
theorem spectralEmpiricalMeasure_toMeasure (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) :
    (spectralEmpiricalMeasure n M : Measure ℂ) =
      ∑ i : Fin n, (n : ℝ≥0∞)⁻¹ • Measure.dirac (Polynomial.polyRoots n M.charpoly i) := by
  rw [spectralEmpiricalMeasure_def]
  dsimp only
  rw [Polynomial.polyEmpiricalMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]

/-- Evaluation of `Matrix.spectralEmpiricalMeasure n M` on a measurable set `s ⊆ ℂ`. -/
@[simp]
theorem spectralEmpiricalMeasure_apply (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ)
    {s : Set ℂ} (hs : MeasurableSet s) :
    (spectralEmpiricalMeasure n M : Measure ℂ) s =
      (n : ℝ≥0∞)⁻¹ *
        ∑ i : Fin n, s.indicator (1 : ℂ → ℝ≥0∞) (Polynomial.polyRoots n M.charpoly i) := by
  rw [spectralEmpiricalMeasure_def]
  dsimp only
  rw [Polynomial.polyEmpiricalMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hs, Fintype.card_fin]

/-- `Matrix.spectralEmpiricalMeasure n` depends measurably on the complex matrix `M`. -/
@[fun_prop]
theorem measurable_spectralEmpiricalMeasure (n : ℕ) [NeZero n] :
    Measurable (spectralEmpiricalMeasure n) := by
  have heq : spectralEmpiricalMeasure n =
      fun M ↦ Polynomial.polyEmpiricalMeasure n
        (∑ i : Fin (n + 1),
          Polynomial.C (M.charpoly.coeff i.val) * Polynomial.X ^ (i : ℕ)) := by
    funext M
    rw [spectralEmpiricalMeasure_def]
    dsimp only
    rw [← charpoly_eq_sum_coeffs M]
  rw [heq]
  exact Polynomial.measurable_polyEmpiricalMeasure_of_coeffs n
    (measurable_pi_iff.mpr fun i ↦ measurable_charpoly_coeff n i.val)

/-- The spectral counting measure `∑ i, δ_{λ_i}` of an `n × n` complex matrix `M` (for
`n ≠ 0`), obtained by scaling `Matrix.spectralEmpiricalMeasure n M` by `n`. -/
noncomputable def spectralCountingMeasure (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) :
    Measure ℂ :=
  (n : ℝ≥0∞) • (spectralEmpiricalMeasure n M : Measure ℂ)

/-- Definitional unfolding of `Matrix.spectralCountingMeasure`. -/
theorem spectralCountingMeasure_def (n : ℕ) [NeZero n] :
    spectralCountingMeasure n =
      fun M : Matrix (Fin n) (Fin n) ℂ ↦
        (n : ℝ≥0∞) • (spectralEmpiricalMeasure n M : Measure ℂ) := by
  rfl

/-- `Matrix.spectralCountingMeasure n M` equals the sum of Dirac masses at the ordered
characteristic roots of `M`. -/
theorem spectralCountingMeasure_eq_sum_dirac (n : ℕ) [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) :
    spectralCountingMeasure n M =
      ∑ i : Fin n, Measure.dirac (Polynomial.polyRoots n M.charpoly i) := by
  rw [spectralCountingMeasure_def]
  dsimp only
  rw [spectralEmpiricalMeasure_toMeasure, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [smul_smul, ENNReal.mul_inv_cancel hn0 hnt, one_smul]

/-- Evaluation of `Matrix.spectralCountingMeasure n M` on a measurable set `s ⊆ ℂ`. -/
@[simp]
theorem spectralCountingMeasure_apply (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ)
    {s : Set ℂ} (hs : MeasurableSet s) :
    spectralCountingMeasure n M s =
      ∑ i : Fin n, s.indicator (1 : ℂ → ℝ≥0∞) (Polynomial.polyRoots n M.charpoly i) := by
  rw [spectralCountingMeasure_eq_sum_dirac]
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply' _ hs]

/-- The total mass of `Matrix.spectralCountingMeasure n M` is `n`. -/
theorem spectralCountingMeasure_univ (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) :
    spectralCountingMeasure n M Set.univ = n := by
  rw [spectralCountingMeasure_def]
  dsimp only
  rw [smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- `Matrix.spectralCountingMeasure n M` is a finite measure on `ℂ`. -/
instance isFiniteMeasure_spectralCountingMeasure (n : ℕ) [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) :
    IsFiniteMeasure (spectralCountingMeasure n M) := by
  refine ⟨?_⟩
  rw [spectralCountingMeasure_univ]
  exact ENNReal.natCast_lt_top n

end SpectralMeasures

/-! ### 3. Spectral Linear Statistics -/

section SpectralLinearStatistics

/-- The spectral linear statistic `∑ i : Fin n, f (λ_i)` of a complex `n × n` matrix `M`
evaluated against a real-valued test function `f : ℂ → ℝ`. -/
noncomputable def spectralLinearStat (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) : ℝ :=
  ∑ i : Fin n, f (Polynomial.polyRoots n M.charpoly i)

/-- Definitional unfolding of `Matrix.spectralLinearStat`. -/
theorem spectralLinearStat_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    spectralLinearStat n M =
      fun f : ℂ → ℝ ↦ ∑ i : Fin n, f (Polynomial.polyRoots n M.charpoly i) := by
  rfl

/-- Applied formula for `Matrix.spectralLinearStat`. -/
@[simp]
theorem spectralLinearStat_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) :
    spectralLinearStat n M f = ∑ i : Fin n, f (Polynomial.polyRoots n M.charpoly i) := by
  rfl

/-- Additivity of `Matrix.spectralLinearStat` in the test function. -/
theorem spectralLinearStat_add (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (f g : ℂ → ℝ) :
    spectralLinearStat n M (f + g) = spectralLinearStat n M f + spectralLinearStat n M g := by
  simp only [spectralLinearStat_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- Subtractivity of `Matrix.spectralLinearStat` in the test function. -/
theorem spectralLinearStat_sub (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (f g : ℂ → ℝ) :
    spectralLinearStat n M (f - g) = spectralLinearStat n M f - spectralLinearStat n M g := by
  simp only [spectralLinearStat_apply, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `Matrix.spectralLinearStat` in the test function. -/
theorem spectralLinearStat_smul (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (f : ℂ → ℝ) :
    spectralLinearStat n M (c • f) = c * spectralLinearStat n M f := by
  simp only [spectralLinearStat_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Evaluation of `Matrix.spectralLinearStat` on a constant test function. -/
theorem spectralLinearStat_const (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) :
    spectralLinearStat n M (fun _ ↦ c) = (n : ℝ) * c := by
  simp only [spectralLinearStat_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Evaluation of `Matrix.spectralLinearStat` on the zero test function. -/
theorem spectralLinearStat_zero (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    spectralLinearStat n M 0 = 0 := by
  simp only [spectralLinearStat_apply, Pi.zero_apply, Finset.sum_const_zero]

/-- `Matrix.spectralLinearStat n M f` equals the multiset sum `(M.charpoly.roots.map f).sum`. -/
theorem spectralLinearStat_eq_roots_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) :
    spectralLinearStat n M f = (M.charpoly.roots.map f).sum := by
  rw [spectralLinearStat_apply]
  have hsum :
      ∑ i : Fin n, f (Polynomial.polyRoots n M.charpoly i) =
        ((Multiset.ofList (List.ofFn (Polynomial.polyRoots n M.charpoly))).map f).sum := by
    rw [← List.sum_ofFn, ← Multiset.sum_coe, Multiset.map_coe, List.map_ofFn]
    rfl
  rw [hsum, Polynomial.multiset_polyRoots_eq_roots (charpoly_ne_zero M) (charpoly_natDegree M)]

/-- `Matrix.spectralLinearStat n M f` equals `n` times the integral of `f` against
`Matrix.spectralEmpiricalMeasure n M`, for every (not necessarily measurable) `f : ℂ → ℝ`. -/
theorem spectralLinearStat_eq_n_mul_integral_spectralEmpiricalMeasure {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) :
    spectralLinearStat n M f =
      (n : ℝ) * ∫ z, f z ∂(spectralEmpiricalMeasure n M : Measure ℂ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [spectralLinearStat_eq_roots_sum, spectralEmpiricalMeasure_def,
    Polynomial.integral_polyEmpiricalMeasure (charpoly_ne_zero M) (charpoly_natDegree M) f,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- `Matrix.spectralLinearStat n M f` equals the integral of `f` against
`Matrix.spectralCountingMeasure n M`, for every (not necessarily measurable) `f : ℂ → ℝ`. -/
theorem spectralLinearStat_eq_integral_spectralCountingMeasure {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) (f : ℂ → ℝ) :
    spectralLinearStat n M f = ∫ z, f z ∂(spectralCountingMeasure n M) := by
  rw [spectralCountingMeasure_def, integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul, spectralLinearStat_eq_n_mul_integral_spectralEmpiricalMeasure]

/-- For every Borel-measurable test function `f : ℂ → ℝ`, `M ↦ Matrix.spectralLinearStat n M f`
is Borel-measurable on `Matrix (Fin n) (Fin n) ℂ`. -/
@[fun_prop]
theorem measurable_spectralLinearStat (n : ℕ) {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable fun M : Matrix (Fin n) (Fin n) ℂ ↦ spectralLinearStat n M f := by
  simp_rw [spectralLinearStat_apply]
  exact Finset.measurable_sum _ fun i _ ↦
    hf.comp ((measurable_pi_apply i).comp (measurable_polyRoots_charpoly n))

end SpectralLinearStatistics

/-! ### 4. Characteristic Polynomial Evaluation and Log-Determinant Identities -/

section LogDeterminant

/-- Evaluating `M.charpoly` at `z : ℂ` equals `(z • 1 - M).det`. -/
theorem charpoly_eval_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    M.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one]
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, mul_zero]

/-- Evaluating `M.charpoly` at `z : ℂ` equals the linear-factor product
`∏ i : Fin n, (z - Polynomial.polyRoots n M.charpoly i)`. -/
theorem charpoly_eval_eq_prod_polyRoots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    M.charpoly.eval z = ∏ i : Fin n, (z - Polynomial.polyRoots n M.charpoly i) := by
  have hfac :=
    Polynomial.eq_C_coeff_mul_prod_polyRoots (charpoly_ne_zero M) (charpoly_natDegree M)
  rw [charpoly_coeff_self M, map_one, one_mul] at hfac
  conv_lhs => rw [hfac]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- **Guarded logarithmic-determinant identity**: whenever `(z • 1 - M).det ≠ 0`,
`log ‖(z • 1 - M).det‖ = spectralLinearStat n M (fun w ↦ log ‖w - z‖)`. -/
theorem log_norm_det_sub_eq_spectralLinearStat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hz : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det ≠ 0) :
    Real.log ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det‖ =
      spectralLinearStat n M (fun w ↦ Real.log ‖w - z‖) := by
  have hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det =
      ∏ i : Fin n, (z - Polynomial.polyRoots n M.charpoly i) :=
    (charpoly_eval_eq_det M z).symm.trans (charpoly_eval_eq_prod_polyRoots M z)
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ‖z - Polynomial.polyRoots n M.charpoly i‖ ≠ 0 := by
    intro i _
    rw [norm_ne_zero_iff]
    intro hi
    apply hz
    rw [hdet]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hdet, norm_prod, Real.log_prod hne, spectralLinearStat_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sub_rev]

/-- Logarithmic determinant of a matrix quotient `A * B⁻¹` for invertible complex matrices `A`
and `B`. -/
theorem log_norm_det_mul_inv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) :
    Real.log ‖(A * B⁻¹).det‖ = Real.log ‖A.det‖ - Real.log ‖B.det‖ := by
  have hB_inv_det : (B⁻¹).det = (B.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [Matrix.det_mul, hB_inv_det, norm_mul, norm_inv,
    Real.log_mul (norm_ne_zero_iff.mpr hA) (inv_ne_zero (norm_ne_zero_iff.mpr hB)),
    Real.log_inv, sub_eq_add_neg]

end LogDeterminant

/-! ### 5. Concrete `2 × 2` Spectral Witness -/

section Witness

/-- Concrete `2 × 2` spectral witness on the diagonal matrix with entries `1` and `2`, verifying
non-vacuity of the empirical spectral measure, counting measure, linear statistic, and guarded
logarithmic-determinant identity at `z = 3`. -/
theorem exists_fin_two_spectral_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
    M.charpoly.roots = Multiset.ofList [1, 2] ∧
      spectralLinearStat 2 M Complex.re = 3 ∧
      ∫ z, z.re ∂(spectralEmpiricalMeasure 2 M : Measure ℂ) = 3 / 2 ∧
      spectralCountingMeasure 2 M Set.univ = 2 ∧
      ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det ≠ 0 ∧
      Real.log ‖((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det‖ =
        Real.log 2 ∧
      spectralLinearStat 2 M (fun w ↦ Real.log ‖w - 3‖) = Real.log 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
  have hchar : M.charpoly = (X - C 1) * (X - C 2) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    rfl
  have hroots : M.charpoly.roots = Multiset.ofList [1, 2] := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 2)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hstat_re : spectralLinearStat 2 M Complex.re = 3 := by
    rw [spectralLinearStat_eq_roots_sum, hroots]
    norm_num
  have hint_re : ∫ z, z.re ∂(spectralEmpiricalMeasure 2 M : Measure ℂ) = 3 / 2 := by
    have hmul := spectralLinearStat_eq_n_mul_integral_spectralEmpiricalMeasure M Complex.re
    rw [hstat_re] at hmul
    norm_num at hmul ⊢
    linarith
  have hdet_val : ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = 2 := by
    rw [← charpoly_eval_eq_det M 3, hchar]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    norm_num
  have hdet_ne : ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det ≠ 0 := by
    rw [hdet_val]
    norm_num
  have hlog : Real.log ‖((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det‖ = Real.log 2 := by
    rw [hdet_val]
    norm_num
  have hstat_log : spectralLinearStat 2 M (fun w ↦ Real.log ‖w - 3‖) = Real.log 2 := by
    rw [← log_norm_det_sub_eq_spectralLinearStat M hdet_ne]
    exact hlog
  refine ⟨hroots, hstat_re, hint_re, spectralCountingMeasure_univ 2 M, hdet_ne, hlog, hstat_log⟩

end Witness

end Matrix
