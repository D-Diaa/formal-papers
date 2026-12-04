module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Borell–TIS Concentration and Sudakov–Fernique Comparison for Centered Gaussian Processes

This module develops the theory of real-valued centered Gaussian processes
(`IsGaussianProcess X P` with `∀ t, ∫ ω, X t ω ∂P = 0`) and establishes both the finite-index and
the compact pseudo-metric space Borell–TIS concentration and Sudakov–Fernique Gaussian comparison
inequalities:

1. **Centered Gaussian process constructors**: proves Gaussianity
   (`ProbabilityTheory.isGaussianProcess_linear_pi_gaussianReal_family`,
   `ProbabilityTheory.isGaussianProcess_linear_pi_gaussianReal`) and zero mean
   (`ProbabilityTheory.integral_linear_pi_gaussianReal_family`,
   `ProbabilityTheory.integral_linear_pi_gaussianReal`) for linear functionals on product
   Gaussian spaces `Measure.pi (fun _ : ι ↦ gaussianReal 0 v)`.
2. **Finite-index covariance factorization, Borell–TIS, and Sudakov–Fernique**: represents any
   finite marginal `(X i)_{i ∈ I}` via the symmetric positive-semidefinite square root of its
   covariance matrix on `Measure.pi (fun _ : I ↦ gaussianReal 0 1)`, deducing sharp one-sided and
   two-sided finite-index Borell–TIS tails from Gross's Gaussian logarithmic Sobolev concentration
   and finite-index Sudakov–Fernique comparison across two possibly distinct probability spaces.
3. **Compact pseudo-metric space Borell–TIS and Sudakov–Fernique**: proves uniform boundedness of
   marginal variances, `L¹` integrability and monotone expectation convergence along countable dense
   subsets without generic chaining, and derives the full Borell–TIS upper/two-sided tail bounds and
   two-space Sudakov–Fernique comparison for continuous centered Gaussian processes on compact
   nonempty pseudo-metric spaces (`sSup` and `iSup` forms).
4. **Benchmark and sharpness witnesses**: verifies the single-point standard Gaussian benchmark and
   proves that shifting by any positive constant preserves Gaussianity and increment second moments
   while strictly reversing the Sudakov–Fernique inequality, demonstrating necessity of
   centeredness.

## Main declarations

* `ProbabilityTheory.isGaussianProcess_linear_pi_gaussianReal_family`,
  `ProbabilityTheory.integral_linear_pi_gaussianReal_family`,
  `ProbabilityTheory.isGaussianProcess_linear_pi_gaussianReal`,
  `ProbabilityTheory.integral_linear_pi_gaussianReal`.
* `ProbabilityTheory.integrable_sup'_of_centered_isGaussianProcess`,
  `ProbabilityTheory.borell_tis_finset_le`,
  `ProbabilityTheory.borell_tis_finset_lt`,
  `ProbabilityTheory.borell_tis_finset_abs`,
  `ProbabilityTheory.sudakov_fernique_finset`.
* `ProbabilityTheory.bddAbove_range_integral_sq_of_centered_isGaussianProcess`,
  `ProbabilityTheory.sSup_range_integral_sq_nonneg_of_centered_isGaussianProcess`,
  `ProbabilityTheory.integrable_sSup_of_centered_isGaussianProcess`,
  `ProbabilityTheory.integrable_iSup_of_centered_isGaussianProcess`.
* `ProbabilityTheory.borell_tis_sSup_of_le`, `ProbabilityTheory.borell_tis_sSup_lt_of_le`,
  `ProbabilityTheory.borell_tis_sSup_abs_of_le`, `ProbabilityTheory.borell_tis_sSup`,
  `ProbabilityTheory.borell_tis_sSup_lt`, `ProbabilityTheory.borell_tis_sSup_abs`,
  `ProbabilityTheory.borell_tis_iSup_of_le`, `ProbabilityTheory.borell_tis_iSup_lt_of_le`,
  `ProbabilityTheory.borell_tis_iSup_abs_of_le`, `ProbabilityTheory.borell_tis_iSup`,
  `ProbabilityTheory.borell_tis_iSup_lt`, `ProbabilityTheory.borell_tis_iSup_abs`.
* `ProbabilityTheory.sudakov_fernique_sSup`, `ProbabilityTheory.sudakov_fernique_iSup`,
  `ProbabilityTheory.sudakov_fernique_sSup_same`, `ProbabilityTheory.sudakov_fernique_iSup_same`.
* `ProbabilityTheory.borell_tis_unit_gaussianReal`,
  `ProbabilityTheory.sudakov_fernique_shift_gt`,
  `ProbabilityTheory.sudakov_fernique_uncentered_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Centered Gaussian Process API -/

section CenteredAPI

private def IsCenteredGP {Ω T : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  IsGaussianProcess X P ∧ ∀ t : T, ∫ ω, X t ω ∂P = 0

private theorem isCenteredGP_def {Ω T : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ)
    (P : Measure Ω) :
    IsCenteredGP X P = (IsGaussianProcess X P ∧ ∀ t : T, ∫ ω, X t ω ∂P = 0) := rfl

private theorem isCenteredGP_iff {Ω T : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ}
    {P : Measure Ω} :
    IsCenteredGP X P ↔ IsGaussianProcess X P ∧ ∀ t : T, ∫ ω, X t ω ∂P = 0 := iff_of_eq rfl

section Projections

variable {Ω T S : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ} {P : Measure Ω}

private theorem IsCenteredGP.isGaussianProcess (hX : IsCenteredGP X P) :
    IsGaussianProcess X P := hX.1

private theorem IsCenteredGP.integral_eq_zero (hX : IsCenteredGP X P) (t : T) :
    ∫ ω, X t ω ∂P = 0 := hX.2 t

private theorem IsCenteredGP.isProbabilityMeasure (hX : IsCenteredGP X P) :
    IsProbabilityMeasure P := hX.1.isProbabilityMeasure

private theorem IsCenteredGP.hasGaussianLaw_eval (hX : IsCenteredGP X P) (t : T) :
    HasGaussianLaw (X t) P := hX.1.hasGaussianLaw_eval t

private theorem IsCenteredGP.integrable (hX : IsCenteredGP X P) (t : T) :
    Integrable (X t) P := (hX.hasGaussianLaw_eval t).integrable

private theorem IsCenteredGP.memLp_two (hX : IsCenteredGP X P) (t : T) :
    MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two

private theorem IsCenteredGP.comp_right (hX : IsCenteredGP X P) (f : S → T) :
    IsCenteredGP (X ∘ f) P := ⟨hX.1.comp_right f, fun s ↦ hX.2 (f s)⟩

private theorem IsCenteredGP.smul (hX : IsCenteredGP X P) (c : T → ℝ) :
    IsCenteredGP (fun t ω ↦ c t * X t ω) P :=
  ⟨hX.1.smul c, fun t ↦ by simp [integral_const_mul, hX.2 t]⟩

private theorem IsCenteredGP.neg (hX : IsCenteredGP X P) : IsCenteredGP (-X) P := by
  simpa [Pi.neg_def] using hX.smul (fun _ ↦ -1)

private theorem IsCenteredGP.fun_neg (hX : IsCenteredGP X P) :
    IsCenteredGP (fun t ω ↦ -X t ω) P := hX.neg

private theorem IsCenteredGP.const_smul (hX : IsCenteredGP X P) (c : ℝ) :
    IsCenteredGP (c • X) P := hX.smul (fun _ ↦ c)

private theorem IsCenteredGP.fun_const_smul (hX : IsCenteredGP X P) (c : ℝ) :
    IsCenteredGP (fun t ω ↦ c * X t ω) P := hX.smul (fun _ ↦ c)

end Projections

/-- Any family of linear functionals `X t ω = ∑ a : ι, c t a * ω a` of finitely many independent
centered Gaussian coordinates `ω ~ Measure.pi (fun a : ι ↦ gaussianReal 0 (v a))` forms a
Gaussian process. -/
theorem isGaussianProcess_linear_pi_gaussianReal_family {T ι : Type*} [Fintype ι]
    (c : T → ι → ℝ) (v : ι → ℝ≥0) :
    IsGaussianProcess (fun t (ω : ι → ℝ) ↦ ∑ a : ι, c t a * ω a)
      (Measure.pi fun a : ι ↦ gaussianReal 0 (v a)) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun a : ι ↦ gaussianReal 0 (v a)
  have hcoord (a : ι) : HasGaussianLaw (fun ω : ι → ℝ ↦ ω a) μ :=
    ((measurePreserving_eval (fun b : ι ↦ gaussianReal 0 (v b)) a).hasLaw).hasGaussianLaw
  have hindep : iIndepFun (fun a (ω : ι → ℝ) ↦ ω a) μ :=
    iIndepFun_pi (μ := fun b : ι ↦ gaussianReal 0 (v b)) (X := fun _ ↦ id) fun _ ↦
      aemeasurable_id
  have hid : HasGaussianLaw (fun ω : ι → ℝ ↦ ω) μ := hindep.hasGaussianLaw hcoord
  refine ⟨fun I ↦ ?_⟩
  let L : (ι → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i : I ↦ ∑ a : ι, c i.1 a • ContinuousLinearMap.proj a
  have heq : (fun ω : ι → ℝ ↦ I.restrict (fun s ↦ ∑ a : ι, c s a * ω a)) = L := by
    ext ω i
    simp [L, smul_eq_mul]
  rw [heq]
  exact hid.map L

/-- Every linear functional `ω ↦ ∑ a : ι, c t a * ω a` of finitely many independent centered
Gaussian coordinates `ω ~ Measure.pi (fun a : ι ↦ gaussianReal 0 (v a))` has expectation
zero. -/
theorem integral_linear_pi_gaussianReal_family {T ι : Type*} [Fintype ι]
    (c : T → ι → ℝ) (v : ι → ℝ≥0) (t : T) :
    ∫ ω : ι → ℝ, (∑ a : ι, c t a * ω a)
        ∂(Measure.pi fun a : ι ↦ gaussianReal 0 (v a)) = 0 := by
  let μ : Measure (ι → ℝ) := Measure.pi fun a : ι ↦ gaussianReal 0 (v a)
  have hcoord (a : ι) : HasGaussianLaw (fun ω : ι → ℝ ↦ ω a) μ :=
    ((measurePreserving_eval (fun b : ι ↦ gaussianReal 0 (v b)) a).hasLaw).hasGaussianLaw
  rw [integral_finsetSum Finset.univ fun a _ ↦ ((hcoord a).integrable).const_mul (c t a)]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hm : ∫ ω, ω a ∂μ = 0 := by
    have hmp := measurePreserving_eval (fun b : ι ↦ gaussianReal 0 (v b)) a
    have h1 : ∫ ω, ω a ∂μ = ∫ x : ℝ, x ∂μ.map (Function.eval a) := by
      simpa using (integral_map (μ := μ) (measurable_pi_apply a).aemeasurable
        aestronglyMeasurable_id).symm
    rw [hmp.map_eq] at h1
    simpa using h1
  rw [integral_const_mul, hm, mul_zero]

/-- Any family of linear functionals `X t ω = ∑ a : ι, c t a * ω a` on the homogeneous centered
Gaussian product space `Measure.pi (fun _ : ι ↦ gaussianReal 0 v)` is a Gaussian process. -/
theorem isGaussianProcess_linear_pi_gaussianReal {T ι : Type*} [Fintype ι]
    (c : T → ι → ℝ) (v : ℝ≥0) :
    IsGaussianProcess (fun t (ω : ι → ℝ) ↦ ∑ a : ι, c t a * ω a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v) :=
  isGaussianProcess_linear_pi_gaussianReal_family c (fun _ ↦ v)

/-- Every linear functional `ω ↦ ∑ a : ι, c t a * ω a` on the homogeneous centered Gaussian
product space `Measure.pi (fun _ : ι ↦ gaussianReal 0 v)` has expectation zero. -/
theorem integral_linear_pi_gaussianReal {T ι : Type*} [Fintype ι]
    (c : T → ι → ℝ) (v : ℝ≥0) (t : T) :
    ∫ ω : ι → ℝ, (∑ a : ι, c t a * ω a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 v) = 0 :=
  integral_linear_pi_gaussianReal_family c (fun _ ↦ v) t

private lemma isCenteredGP_linear_pi_gaussianReal {T ι : Type*} [Fintype ι]
    (c : T → ι → ℝ) (v : ℝ≥0) :
    IsCenteredGP (fun t (ω : ι → ℝ) ↦ ∑ a : ι, c t a * ω a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v) :=
  ⟨isGaussianProcess_linear_pi_gaussianReal c v, integral_linear_pi_gaussianReal c v⟩

end CenteredAPI

/-! ### 2. Finite-Index Covariance Factorization, Borell–TIS, and Sudakov–Fernique -/

section FiniteIndex

private lemma finset_sup'_eq_univ_sup' {α : Type*} {I : Finset α} (hI : I.Nonempty) (g : α → ℝ) :
    I.sup' hI g =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hI.to_subtype) (fun i : I ↦ g i.1) :=
  le_antisymm
    (Finset.sup'_le hI _ fun t ht ↦
      Finset.le_sup' (fun i : I ↦ g i.1) (Finset.mem_univ ⟨t, ht⟩))
    (Finset.sup'_le (Finset.univ_nonempty_iff.mpr hI.to_subtype) _ fun i _ ↦ Finset.le_sup' g i.2)

private lemma covMatrix_posSemidef {Ω T : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ}
    {P : Measure Ω} (hX : IsCenteredGP X P) (I : Finset T) :
    (Matrix.of fun i j : I ↦ ∫ ω, X i ω * X j ω ∂P).PosSemidef := by
  let S : Matrix I I ℝ := Matrix.of fun i j : I ↦ ∫ ω, X i ω * X j ω ∂P
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  · have hint (i j : I) : Integrable (fun ω ↦ v i * ((X i ω * X j ω) * v j)) P :=
      (((hX.memLp_two i).integrable_mul (hX.memLp_two j)).mul_const (v j)).const_mul (v i)
    have hdot : star v ⬝ᵥ S *ᵥ v = ∫ ω, (∑ i : I, v i * X i ω) ^ 2 ∂P := by
      simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, star_trivial]
      have hrow (i : I) : v i * ∑ j : I, (∫ ω, X i ω * X j ω ∂P) * v j =
          ∫ ω, ∑ j : I, v i * ((X i ω * X j ω) * v j) ∂P := by
        rw [Finset.mul_sum, integral_finsetSum Finset.univ fun j _ ↦ hint i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_mul_const]
      simp_rw [hrow]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]
    exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma map_toLp_restrict_eq_multivariateGaussian {Ω T : Type*} [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGP X P) (I : Finset T)
    [DecidableEq T] :
    P.map (fun ω ↦ toLp 2 (I.restrict (X · ω))) =
      multivariateGaussian 0 (Matrix.of fun i j : I ↦ ∫ ω, X i ω * X j ω ∂P) := by
  have := hX.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ I := fun ω ↦ toLp 2 (I.restrict (X · ω))
  let S : Matrix I I ℝ := Matrix.of fun i j : I ↦ ∫ ω, X i ω * X j ω ∂P
  have hS : S.PosSemidef := covMatrix_posSemidef hX I
  have hZ : HasGaussianLaw Z P := (hX.isGaussianProcess.hasGaussianLaw I).toLp_pi 2
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ I)
  ext x
  change charFun (P.map Z) x = charFun (multivariateGaussian 0 S) x
  rw [hZ.charFun_map_eq x, charFun_multivariateGaussian hS x]
  have hinner (ω : Ω) : ⟪x, Z ω⟫ = ∑ i : I, x i * X i ω := by
    simp [Z, PiLp.inner_apply, mul_comm]
  have hmean : P[fun ω ↦ ⟪x, Z ω⟫] = 0 := by
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ fun (i : I) _ ↦ (hX.integrable i.1).const_mul (x i)]
    exact Finset.sum_eq_zero fun (i : I) _ ↦ by
      rw [integral_const_mul, hX.integral_eq_zero i.1, mul_zero]
  have hmem : MemLp (fun ω ↦ ⟪x, Z ω⟫) 2 P := by
    simp_rw [hinner]
    exact memLp_finsetSum Finset.univ fun (i : I) _ ↦ (hX.memLp_two i.1).const_mul (x i)
  have hvar : Var[fun ω ↦ ⟪x, Z ω⟫; P] = x.ofLp ⬝ᵥ S *ᵥ x.ofLp := by
    rw [variance_eq_sub hmem, hmean]
    simp only [Pi.pow_apply, zero_pow two_ne_zero, sub_zero, hinner]
    have hint (i j : I) : Integrable (fun ω ↦ x i * ((X i.1 ω * X j.1 ω) * x j)) P :=
      (((hX.memLp_two i.1).integrable_mul (hX.memLp_two j.1)).mul_const (x j)).const_mul (x i)
    have hexp (ω : Ω) : (∑ i : I, x i * X i.1 ω) ^ 2 =
        ∑ i : I, ∑ j : I, x i * ((X i.1 ω * X j.1 ω) * x j) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_const]
  simp [hmean, hvar]

/-- Covariance square-root representation of `I.sup' hI (X · ω)` on
`Measure.pi (fun _ : I ↦ gaussianReal 0 1)`. -/
private lemma exists_matrix_law_sup'_eq_pi_gaussianReal {Ω T : Type*} [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGP X P) {I : Finset T}
    (hI : I.Nonempty) :
    ∃ A : I → I → ℝ,
      AEMeasurable (fun ω ↦ I.sup' hI (fun t ↦ X t ω)) P ∧
      P.map (fun ω ↦ I.sup' hI (fun t ↦ X t ω)) =
        (Measure.pi fun _ : I ↦ gaussianReal 0 1).map
          (fun g : I → ℝ ↦
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hI.to_subtype)
              fun i : I ↦ ∑ a : I, A i a * g a) ∧
      (∀ i j : I, ∑ a : I, A i a * A j a = ∫ ω, X i ω * X j ω ∂P) ∧
      (∀ i : I, ∑ a : I, (A i a) ^ 2 = ∫ ω, (X i ω) ^ 2 ∂P) ∧
      (∀ i j : I, ∑ a : I, (A i a - A j a) ^ 2 = ∫ ω, (X i ω - X j ω) ^ 2 ∂P) := by
  classical
  have := hX.isProbabilityMeasure
  have : Nonempty I := hI.to_subtype
  let S : Matrix I I ℝ := Matrix.of fun i j : I ↦ ∫ ω, X i ω * X j ω ∂P
  have hS : S.PosSemidef := covMatrix_posSemidef hX I
  let M : Matrix I I ℝ := CFC.sqrt S
  have hM_herm : M.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hMM : M * M = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hM_symm (i j : I) : M j i = M i j := by
    have h := congr_arg (fun B : Matrix I I ℝ ↦ B i j) hM_herm.eq
    simpa [Matrix.conjTranspose_apply] using h
  have hdot (i j : I) : ∑ a : I, M i a * M j a = ∫ ω, X i ω * X j ω ∂P := by
    calc ∑ a : I, M i a * M j a = ∑ a : I, M i a * M a j :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hM_symm j a]
      _ = (M * M) i j := Matrix.mul_apply.symm
      _ = S i j := by rw [hMM]
      _ = ∫ ω, X i ω * X j ω ∂P := rfl
  have hdiag (i : I) : ∑ a : I, (M i a) ^ 2 = ∫ ω, (X i ω) ^ 2 ∂P := by
    simpa [sq] using hdot i i
  have hdiff (i j : I) : ∑ a : I, (M i a - M j a) ^ 2 = ∫ ω, (X i ω - X j ω) ^ 2 ∂P := by
    have h1 : ∑ a : I, (M i a - M j a) ^ 2 =
        ∑ a : I, (M i a) ^ 2 + ∑ a : I, (M j a) ^ 2 - 2 * ∑ a : I, M i a * M j a := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hi2 : Integrable (fun ω ↦ (X i ω) ^ 2) P := (hX.memLp_two i).integrable_sq
    have hj2 : Integrable (fun ω ↦ (X j ω) ^ 2) P := (hX.memLp_two j).integrable_sq
    have hij : Integrable (fun ω ↦ X i ω * X j ω) P :=
      (hX.memLp_two i).integrable_mul (hX.memLp_two j)
    have h2 : ∫ ω, (X i ω - X j ω) ^ 2 ∂P =
        ∫ ω, (X i ω) ^ 2 ∂P + ∫ ω, (X j ω) ^ 2 ∂P - 2 * ∫ ω, X i ω * X j ω ∂P := by
      have hpt : (fun ω ↦ (X i ω - X j ω) ^ 2) =
          fun ω ↦ ((X i ω) ^ 2 + (X j ω) ^ 2) - 2 * (X i ω * X j ω) := funext fun _ ↦ by ring
      rw [hpt, integral_sub (hi2.fun_add hj2) (hij.const_mul 2), integral_add hi2 hj2,
        integral_const_mul]
    rw [h1, hdiag i, hdiag j, hdot i j, h2]
  let Z : Ω → EuclideanSpace ℝ I := fun ω ↦ toLp 2 (I.restrict (X · ω))
  have hZ_aem : AEMeasurable Z P := ((hX.isGaussianProcess.hasGaussianLaw I).toLp_pi 2).aemeasurable
  let ψ : EuclideanSpace ℝ I → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ z i
  have hψ_cont : Continuous ψ :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ PiLp.continuous_apply 2 _ i
  have hsup_eq (ω : Ω) : I.sup' hI (fun t ↦ X t ω) = ψ (Z ω) :=
    finset_sup'_eq_univ_sup' hI (fun t ↦ X t ω)
  have hsup_aem : AEMeasurable (fun ω ↦ I.sup' hI (fun t ↦ X t ω)) P := by
    simp_rw [hsup_eq]
    exact hψ_cont.measurable.comp_aemeasurable hZ_aem
  let μ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  let Tlin : (I → ℝ) → EuclideanSpace ℝ I :=
    fun g ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M (toLp 2 g)
  have hmapZ : P.map Z = μ.map Tlin := by
    rw [map_toLp_restrict_eq_multivariateGaussian hX I, multivariateGaussian,
      ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext g i
    simp [Tlin, M, S]
  have hmap_sup : P.map (fun ω ↦ I.sup' hI (fun t ↦ X t ω)) =
      μ.map (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun i : I ↦ ∑ a : I, M i a * g a) := by
    have hcomp1 : (fun ω ↦ I.sup' hI (fun t ↦ X t ω)) = ψ ∘ Z := funext hsup_eq
    have hcomp2 : (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        fun i : I ↦ ∑ a : I, M i a * g a) = ψ ∘ Tlin := by
      ext g
      dsimp only [Function.comp_apply, ψ, Tlin]
      congr 1
    rw [hcomp1, hcomp2, ← AEMeasurable.map_map_of_aemeasurable hψ_cont.measurable.aemeasurable
      hZ_aem, hmapZ, Measure.map_map hψ_cont.measurable (by dsimp [Tlin]; fun_prop)]
  exact ⟨fun i a ↦ M i a, hsup_aem, hmap_sup, hdot, hdiag, hdiff⟩

private lemma lipschitzWith_sup'_linear {I : Type*} [Fintype I] [Nonempty I] (A : I → I → ℝ)
    {vSq : ℝ} (_hv : 0 ≤ vSq) (hrow : ∀ i : I, ∑ a : I, (A i a) ^ 2 ≤ vSq) :
    LipschitzWith ⟨Real.sqrt vSq, Real.sqrt_nonneg vSq⟩
      (fun x : EuclideanSpace ℝ I ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ a : I, A i a * x.ofLp a) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change |Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ ∑ a : I, A i a * x.ofLp a) -
      Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ ∑ a : I, A i a * y.ofLp a)| ≤
    Real.sqrt vSq * dist x y
  have hterm (i : I) :
      |∑ a : I, A i a * x.ofLp a - ∑ a : I, A i a * y.ofLp a| ≤ Real.sqrt vSq * dist x y := by
    let w : EuclideanSpace ℝ I := toLp 2 (fun a : I ↦ A i a)
    have hw_norm : ‖w‖ ≤ Real.sqrt vSq := by
      rw [← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.real_norm_sq_eq]
      exact Real.sqrt_le_sqrt (hrow i)
    have hinner : ∑ a : I, A i a * x.ofLp a - ∑ a : I, A i a * y.ofLp a = ⟪w, x - y⟫ := by
      simp only [w, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hinner, dist_eq_norm]
    exact (abs_real_inner_le_norm w (x - y)).trans
      (mul_le_mul_of_nonneg_right hw_norm (norm_nonneg _))
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have h1 := (le_abs_self _).trans (hterm i)
    have h2 : ∑ a : I, A i a * y.ofLp a ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j : I ↦ ∑ a : I, A j a * y.ofLp a) :=
      Finset.le_sup' (fun j : I ↦ ∑ a : I, A j a * y.ofLp a) (Finset.mem_univ i)
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have h1 := (neg_le_abs _).trans (hterm i)
    have h2 : ∑ a : I, A i a * x.ofLp a ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j : I ↦ ∑ a : I, A j a * x.ofLp a) :=
      Finset.le_sup' (fun j : I ↦ ∑ a : I, A j a * x.ofLp a) (Finset.mem_univ i)
    linarith

private lemma integrable_sup'_linear_std {I : Type*} [Fintype I] [Nonempty I] (A : I → I → ℝ) :
    Integrable (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun i : I ↦ ∑ a : I, A i a * g a) (Measure.pi fun _ : I ↦ gaussianReal 0 1) := by
  let μ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  have hlin (i : I) : Integrable (fun g : I → ℝ ↦ |∑ a : I, A i a * g a|) μ :=
    ((isCenteredGP_linear_pi_gaussianReal A 1).integrable i).abs
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hlin i).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).aestronglyMeasurable
    (.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ |∑ a : I, A i a * g a|)
  have habs : |Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ ∑ a : I, A i a * g a)| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : I ↦ |∑ a : I, A i a * g a|) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : I ↦ ∑ a : I, A i a * g a)
      rw [hj]
      linarith [neg_abs_le (∑ a : I, A j a * g a),
        Finset.le_sup' (fun i : I ↦ |∑ a : I, A i a * g a|) (Finset.mem_univ j)]
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        (le_abs_self _).trans (Finset.le_sup' (fun j : I ↦ |∑ a : I, A j a * g a|)
          (Finset.mem_univ i))
  exact habs.trans (hi₀ ▸ Finset.single_le_sum (f := fun i : I ↦ |∑ a : I, A i a * g a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))

/-- For any centered Gaussian process `X` and finite nonempty `I : Finset T`, the finite maximum
`ω ↦ I.sup' hI (fun i ↦ X i ω)` is integrable. -/
theorem integrable_sup'_of_centered_isGaussianProcess {Ω T : Type*} [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    {I : Finset T} (hI : I.Nonempty) :
    Integrable (fun ω ↦ I.sup' hI (fun i ↦ X i ω)) P := by
  have : Nonempty I := hI.to_subtype
  obtain ⟨A, haem, hmap, -, -, -⟩ := exists_matrix_law_sup'_eq_pi_gaussianReal ⟨hX, hX_mean⟩ hI
  have hint_id : Integrable (id : ℝ → ℝ) (P.map (fun ω ↦ I.sup' hI (fun i ↦ X i ω))) := by
    rw [hmap]
    exact (integrable_map_measure aestronglyMeasurable_id
      (Continuous.finset_sup'_apply Finset.univ_nonempty
        fun i _ ↦ by fun_prop).measurable.aemeasurable).mpr (integrable_sup'_linear_std A)
  exact (integrable_map_measure aestronglyMeasurable_id haem).mp hint_id

private lemma integral_eq_integral_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {f : Ω → ℝ} {g : Ω' → ℝ}
    (hf : AEMeasurable f P) (hg : AEMeasurable g Q) (hmap : P.map f = Q.map g) :
    ∫ ω, f ω ∂P = ∫ ω', g ω' ∂Q := by
  calc ∫ ω, f ω ∂P = ∫ x : ℝ, x ∂P.map f := (integral_map hf aestronglyMeasurable_id).symm
    _ = ∫ x : ℝ, x ∂Q.map g := by rw [hmap]
    _ = ∫ ω', g ω' ∂Q := integral_map hg aestronglyMeasurable_id

/-- **Finite-index Borell–TIS upper-tail concentration (`≤` form)**: if every `i ∈ I` satisfies
`∫ ω, (X i ω) ^ 2 ∂P ≤ vSq` with `0 < vSq`, then for all `0 ≤ u`,
`P.real {ω | ∫ M_I + u ≤ M_I ω} ≤ exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_finset_le {Ω T : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    {I : Finset T} (hI : I.Nonempty) {vSq : ℝ}
    (hvSq : ∀ i ∈ I, ∫ ω, (X i ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P + u ≤ I.sup' hI (fun i ↦ X i ω)} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  have := hX.isProbabilityMeasure
  have : Nonempty I := hI.to_subtype
  obtain ⟨A, haem, hmap, -, hdiag, -⟩ :=
    exists_matrix_law_sup'_eq_pi_gaussianReal ⟨hX, hX_mean⟩ hI
  let μ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  let F : (I → ℝ) → ℝ :=
    fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ a : I, A i a * g a
  have hF_meas : Measurable F :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).measurable
  have hmean : ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P = ∫ g, F g ∂μ :=
    integral_eq_integral_of_map_eq haem hF_meas.aemeasurable hmap
  have hlip : LipschitzWith ⟨Real.sqrt vSq, Real.sqrt_nonneg vSq⟩
      (fun x : EuclideanSpace ℝ I ↦ F x.ofLp) :=
    lipschitzWith_sup'_linear A hv.le fun i ↦ (hdiag i).trans_le (hvSq i.1 i.2)
  have htail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith (f := F) hlip hu
  have hKsq : ((⟨Real.sqrt vSq, Real.sqrt_nonneg vSq⟩ : ℝ≥0) : ℝ) ^ 2 = vSq :=
    Real.sq_sqrt hv.le
  change μ.real {g | u ≤ F g - ∫ y, F y ∂μ} ≤
      Real.exp (-u ^ 2 / (2 * ((⟨Real.sqrt vSq, Real.sqrt_nonneg vSq⟩ : ℝ≥0) : ℝ) ^ 2)) at htail
  rw [hKsq] at htail
  have hprob : P.real {ω | ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P + u ≤ I.sup' hI (fun i ↦ X i ω)} =
      μ.real {g | u ≤ F g - ∫ y, F y ∂μ} := by
    let B : Set ℝ := Ici ((∫ g, F g ∂μ) + u)
    have hB : MeasurableSet B := measurableSet_Ici
    have hpre1 : {ω | ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P + u ≤ I.sup' hI (fun i ↦ X i ω)} =
        (fun ω ↦ I.sup' hI (fun i ↦ X i ω)) ⁻¹' B := by
      ext ω; simp [B, hmean]
    have hpre2 : {g | u ≤ F g - ∫ y, F y ∂μ} = F ⁻¹' B := by
      ext g; simp [B, le_sub_iff_add_le']
    rw [hpre1, hpre2, Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable haem hB, hmap,
      Measure.map_apply hF_meas hB]
  rw [hprob]
  exact htail

/-- **Finite-index Borell–TIS strict upper-tail concentration (`<` form)**: if every `i ∈ I`
satisfies `∫ ω, (X i ω) ^ 2 ∂P ≤ vSq` with `0 < vSq`, then for all `0 ≤ u`,
`P.real {ω | ∫ M_I + u < M_I ω} ≤ exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_finset_lt {Ω T : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    {I : Finset T} (hI : I.Nonempty) {vSq : ℝ}
    (hvSq : ∀ i ∈ I, ∫ ω, (X i ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P + u < I.sup' hI (fun i ↦ X i ω)} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  have := hX.isProbabilityMeasure
  have hsub : {ω | ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P + u < I.sup' hI (fun i ↦ X i ω)} ⊆
      {ω | ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P + u ≤ I.sup' hI (fun i ↦ X i ω)} := fun ω h ↦ by
    rw [mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  exact (measureReal_mono hsub).trans (borell_tis_finset_le hX hX_mean hI hvSq hv hu)

/-- Finite-index lower-tail Borell–TIS (`M_I ≤ ∫ M_I - u`) used for sharp two-sided bounds on
compact spaces. -/
private lemma borell_tis_finset_lower_le {Ω T : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ}
    {P : Measure Ω} (hX : IsCenteredGP X P) {I : Finset T} (hI : I.Nonempty)
    {vSq : ℝ} (hvSq : ∀ i ∈ I, ∫ ω, (X i ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | I.sup' hI (fun i ↦ X i ω) ≤ ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P - u} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  have := hX.isProbabilityMeasure
  have : Nonempty I := hI.to_subtype
  obtain ⟨A, haem, hmap, -, hdiag, -⟩ := exists_matrix_law_sup'_eq_pi_gaussianReal hX hI
  let μ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  let F : (I → ℝ) → ℝ :=
    fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ a : I, A i a * g a
  have hF_meas : Measurable F :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).measurable
  have hmean : ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P = ∫ g, F g ∂μ :=
    integral_eq_integral_of_map_eq haem hF_meas.aemeasurable hmap
  have hlip : LipschitzWith ⟨Real.sqrt vSq, Real.sqrt_nonneg vSq⟩
      (fun x : EuclideanSpace ℝ I ↦ -F x.ofLp) :=
    (lipschitzWith_sup'_linear A hv.le fun i ↦ (hdiag i).trans_le (hvSq i.1 i.2)).neg
  have htail := measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (f := fun g ↦ -F g) hlip hu
  have hKsq : ((⟨Real.sqrt vSq, Real.sqrt_nonneg vSq⟩ : ℝ≥0) : ℝ) ^ 2 = vSq :=
    Real.sq_sqrt hv.le
  rw [integral_neg] at htail
  change μ.real {g | u ≤ -F g - -∫ y, F y ∂μ} ≤
    Real.exp (-u ^ 2 / (2 * ((⟨Real.sqrt vSq, Real.sqrt_nonneg vSq⟩ : ℝ≥0) : ℝ) ^ 2)) at htail
  rw [hKsq] at htail
  have hprob : P.real {ω | I.sup' hI (fun i ↦ X i ω) ≤ ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P - u} =
      μ.real {g | u ≤ -F g - -∫ y, F y ∂μ} := by
    let B : Set ℝ := Iic ((∫ g, F g ∂μ) - u)
    have hB : MeasurableSet B := measurableSet_Iic
    have hpre1 : {ω | I.sup' hI (fun i ↦ X i ω) ≤ ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P - u} =
        (fun ω ↦ I.sup' hI (fun i ↦ X i ω)) ⁻¹' B := by
      ext ω; simp [B, hmean]
    have hpre2 : {g | u ≤ -F g - -∫ y, F y ∂μ} = F ⁻¹' B := by
      ext g
      simp only [B, mem_ofPred_eq, mem_preimage, mem_Iic]
      constructor <;> intro h <;> linarith
    rw [hpre1, hpre2, Measure.real, Measure.real,
      ← Measure.map_apply_of_aemeasurable haem hB, hmap,
      Measure.map_apply hF_meas hB]
  rw [hprob]
  exact htail

/-- **Finite-index two-sided Borell–TIS concentration**: if every `i ∈ I` satisfies
`∫ ω, (X i ω) ^ 2 ∂P ≤ vSq` with `0 < vSq`, then for all `0 ≤ u`,
`P.real {ω | u ≤ |M_I ω - ∫ M_I|} ≤ 2 * exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_finset_abs {Ω T : Type*} [MeasurableSpace Ω] {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    {I : Finset T} (hI : I.Nonempty) {vSq : ℝ}
    (hvSq : ∀ i ∈ I, ∫ ω, (X i ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |I.sup' hI (fun i ↦ X i ω) - ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-u ^ 2 / (2 * vSq)) := by
  have := hX.isProbabilityMeasure
  let m : ℝ := ∫ ω', I.sup' hI (fun i ↦ X i ω') ∂P
  have hsub : {ω | u ≤ |I.sup' hI (fun i ↦ X i ω) - m|} ⊆
      {ω | m + u ≤ I.sup' hI (fun i ↦ X i ω)} ∪
        {ω | I.sup' hI (fun i ↦ X i ω) ≤ m - u} := fun ω hω ↦ by
    rw [mem_ofPred_eq, le_abs'] at hω
    exact hω.elim (fun h ↦ Or.inr (by simp only [mem_ofPred_eq]; linarith))
      (fun h ↦ Or.inl (by simp only [mem_ofPred_eq]; linarith))
  calc P.real {ω | u ≤ |I.sup' hI (fun i ↦ X i ω) - m|}
      ≤ P.real {ω | m + u ≤ I.sup' hI (fun i ↦ X i ω)} +
          P.real {ω | I.sup' hI (fun i ↦ X i ω) ≤ m - u} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-u ^ 2 / (2 * vSq)) + Real.exp (-u ^ 2 / (2 * vSq)) :=
        add_le_add (borell_tis_finset_le hX hX_mean hI hvSq hv hu)
          (borell_tis_finset_lower_le ⟨hX, hX_mean⟩ hI hvSq hv hu)
    _ = 2 * Real.exp (-u ^ 2 / (2 * vSq)) := by ring

/-- **Finite-index Sudakov–Fernique Gaussian comparison inequality (two probability spaces)**:
for centered Gaussian processes `X` on `(Ω₁, P₁)` and `Y` on `(Ω₂, P₂)` and any finite nonempty
`I : Finset T`, if `∫ (X i - X j) ^ 2 ∂P₁ ≤ ∫ (Y i - Y j) ^ 2 ∂P₂` for all `i, j ∈ I`, then
`∫ max_{i ∈ I} X i ∂P₁ ≤ ∫ max_{i ∈ I} Y i ∂P₂`. -/
theorem sudakov_fernique_finset {T Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {X : T → Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y : T → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hX : IsGaussianProcess X P₁) (hX_mean : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hY : IsGaussianProcess Y P₂) (hY_mean : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    {I : Finset T} (hI : I.Nonempty)
    (hcomp : ∀ i ∈ I, ∀ j ∈ I,
      ∫ ω, (X i ω - X j ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y i ω - Y j ω) ^ 2 ∂P₂) :
    ∫ ω, I.sup' hI (fun i ↦ X i ω) ∂P₁ ≤ ∫ ω, I.sup' hI (fun i ↦ Y i ω) ∂P₂ := by
  have : Nonempty I := hI.to_subtype
  obtain ⟨AX, haemX, hmapX, -, -, hdiffX⟩ :=
    exists_matrix_law_sup'_eq_pi_gaussianReal ⟨hX, hX_mean⟩ hI
  obtain ⟨AY, haemY, hmapY, -, -, hdiffY⟩ :=
    exists_matrix_law_sup'_eq_pi_gaussianReal ⟨hY, hY_mean⟩ hI
  let μ : Measure (I → ℝ) := Measure.pi fun _ : I ↦ gaussianReal 0 1
  have hFX : Measurable (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun i : I ↦ ∑ a : I, AX i a * g a) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).measurable
  have hFY : Measurable (fun g : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun i : I ↦ ∑ a : I, AY i a * g a) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).measurable
  have hmeanX : ∫ ω, I.sup' hI (fun i ↦ X i ω) ∂P₁ =
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ a : I, AX i a * g a) ∂μ :=
    integral_eq_integral_of_map_eq haemX hFX.aemeasurable hmapX
  have hmeanY : ∫ ω, I.sup' hI (fun i ↦ Y i ω) ∂P₂ =
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ ∑ a : I, AY i a * g a) ∂μ :=
    integral_eq_integral_of_map_eq haemY hFY.aemeasurable hmapY
  rw [hmeanX, hmeanY]
  exact integral_sup'_le_of_sq_sub_le_pi_gaussianReal AX AY fun i j ↦
    (hdiffX i j).trans_le ((hcomp i.1 i.2 j.1 j.2).trans_eq (hdiffY i j).symm)

end FiniteIndex

/-! ### 3. Compact Pseudo-Metric Space Passage: Borell–TIS and Sudakov–Fernique -/

section CompactSpace

private lemma nonempty_range_succ (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩

private lemma monotone_sup'_dense {T : Type*} (f : T → ℝ) (d : ℕ → T) :
    Monotone (fun n : ℕ ↦ (Finset.range (n + 1)).sup' (nonempty_range_succ n)
      fun k ↦ f (d k)) := fun m _ hmn ↦
  Finset.sup'_mono (fun k ↦ f (d k)) (Finset.range_mono (Nat.add_le_add_right hmn 1))
    (nonempty_range_succ m)

private lemma sup'_dense_le_sSup {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : T → ℝ} (hf : Continuous f) (d : ℕ → T) (n : ℕ) :
    (Finset.range (n + 1)).sup' (nonempty_range_succ n) (fun k ↦ f (d k)) ≤
      sSup (Set.range f) :=
  Finset.sup'_le (nonempty_range_succ n) _ fun k _ ↦
    le_csSup (isCompact_range hf).bddAbove (mem_range_self (d k))

private lemma tendsto_sup'_dense_sSup {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] {f : T → ℝ} (hf : Continuous f) {d : ℕ → T} (hd : DenseRange d) :
    Tendsto (fun n : ℕ ↦ (Finset.range (n + 1)).sup' (nonempty_range_succ n)
      fun k ↦ f (d k)) atTop (𝓝 (sSup (Set.range f))) := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦
      (Finset.range (n + 1)).sup' (nonempty_range_succ n) fun k ↦ f (d k)) :=
    ⟨sSup (Set.range f), forall_mem_range.mpr (sup'_dense_le_sSup hf d)⟩
  have heq : (⨆ n : ℕ, (Finset.range (n + 1)).sup' (nonempty_range_succ n)
      fun k ↦ f (d k)) = sSup (Set.range f) := by
    refine le_antisymm (ciSup_le (sup'_dense_le_sSup hf d)) ?_
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
    have hmax : sSup (Set.range f) = f t₀ :=
      le_antisymm (csSup_le (range_nonempty f) (forall_mem_range.mpr fun t ↦ ht₀ (mem_univ t)))
        (le_csSup (isCompact_range hf).bddAbove (mem_range_self t₀))
    rw [hmax]
    refine le_of_forall_lt fun y hy ↦ ?_
    obtain ⟨k, hk⟩ := hd.exists_mem_open (isOpen_lt continuous_const hf) ⟨t₀, hy⟩
    exact lt_of_lt_of_le hk <|
      (Finset.le_sup' (fun j ↦ f (d j)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (le_ciSup hbdd k)
  exact heq ▸ tendsto_atTop_ciSup (monotone_sup'_dense f d) hbdd

private lemma aemeasurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Finset α} (hI : I.Nonempty) {f : α → Ω → ℝ}
    (hf : ∀ i ∈ I, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ I.sup' hI (fun i ↦ f i ω)) P := by
  have : Nonempty I := hI.to_subtype
  have hpi : AEMeasurable (fun ω (i : I) ↦ f i.1 ω) P :=
    AEMeasurable.of_eval fun i ↦ hf i.1 i.2
  have hcont : Continuous (fun z : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  have heq : (fun ω ↦ I.sup' hI (fun i ↦ f i ω)) =
      (fun z : I → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty z) ∘ (fun ω (i : I) ↦ f i.1 ω) :=
    funext fun ω ↦ finset_sup'_eq_univ_sup' hI (fun i ↦ f i ω)
  rw [heq]
  exact hcont.measurable.comp_aemeasurable hpi

private lemma aemeasurable_sSup_abs {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGP X P)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) :
    AEMeasurable (fun ω ↦ sSup (Set.range fun t ↦ |X t ω|)) P := by
  let d : ℕ → T := TopologicalSpace.denseSeq T
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq T
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n ω ↦ (Finset.range (n + 1)).sup' (nonempty_range_succ n)
      fun k ↦ |X (d k) ω|)
    (fun n ↦ aemeasurable_finset_sup' (nonempty_range_succ n)
      fun k _ ↦ continuous_abs.measurable.comp_aemeasurable (hX.1.aemeasurable (d k)))
    (.of_forall fun ω ↦ tendsto_sup'_dense_sSup (continuous_abs.comp (hcont ω)) hd)

private lemma exists_sup_abs_tail_le_quarter {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGP X P)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) :
    ∃ K : ℝ, 1 ≤ K ∧ P.real {ω | K < sSup (Set.range fun t ↦ |X t ω|)} ≤ 1 / 4 := by
  have := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ sSup (Set.range fun t ↦ |X t ω|)
  have hZ_aem : AEMeasurable Z P := aemeasurable_sSup_abs hX hcont
  let A : ℕ → Set Ω := fun k ↦ Z ⁻¹' Iic ((k : ℝ) + 1)
  have hmono : Monotone A := fun m n hmn ω hω ↦
    le_trans hω (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hunion : (⋃ k : ℕ, A k) = Set.univ := by
    ext ω
    simp only [mem_iUnion, A, mem_preimage, mem_Iic, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge (Z ω)
    exact ⟨k, hk.trans (by linarith)⟩
  have htend : Tendsto (fun k : ℕ ↦ P (A k)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) hmono
    rwa [hunion, measure_univ] at h
  have hlt : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_nhds hlt)).exists
  refine ⟨(k : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  have hcompl : {ω | (k : ℝ) + 1 < Z ω} = (A k)ᶜ := by
    ext ω; simp [A, not_le]
  have hnull : NullMeasurableSet (A k) P := hZ_aem.nullMeasurable measurableSet_Iic
  have hprob : P (A k)ᶜ = 1 - P (A k) := prob_compl_eq_one_sub₀ hnull
  rw [hcompl, Measure.real, hprob,
    ENNReal.toReal_sub_of_le (prob_le_one (μ := P)) ENNReal.one_ne_top]
  have hk_real : (3 / 4 : ℝ) ≤ (P (A k)).toReal := by
    have h1 := ENNReal.toReal_mono (measure_ne_top P (A k)) (le_of_lt hk)
    norm_num at h1
    exact h1
  simp only [ENNReal.toReal_one]
  linarith

/-- On a compact nonempty pseudo-metric space `T`, the marginal second moments
`{∫ ω, (X t ω) ^ 2 ∂P | t : T}` of any continuous centered Gaussian process are bounded above. -/
theorem bddAbove_range_integral_sq_of_centered_isGaussianProcess {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) :
    BddAbove (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P) := by
  have hX' : IsCenteredGP X P := ⟨hX, hX_mean⟩
  have := hX'.isProbabilityMeasure
  obtain ⟨K, _, hKtail⟩ := exists_sup_abs_tail_le_quarter hX' hcont
  refine ⟨8 * K ^ 2, forall_mem_range.mpr fun t ↦ ?_⟩
  let vt : ℝ := ∫ ω, (X t ω) ^ 2 ∂P
  have hvt_nonneg : 0 ≤ vt := integral_nonneg fun _ ↦ sq_nonneg _
  change vt ≤ 8 * K ^ 2
  rcases eq_or_lt_of_le hvt_nonneg with hzero | hpos
  · rw [← hzero]; positivity
  · let v : ℝ≥0 := ⟨vt, hpos.le⟩
    have hv_coe : (v : ℝ) = vt := rfl
    have hvar : Var[X t; P] = vt := by
      rw [variance_eq_sub (hX'.memLp_two t), hX'.integral_eq_zero t]
      simp [vt]
    have hmap : P.map (X t) = gaussianReal 0 v := by
      rw [(hX'.hasGaussianLaw_eval t).map_eq_gaussianReal, hX'.integral_eq_zero t, hvar, ← hv_coe,
        Real.toNNReal_coe]
    let B : Set ℝ := {x : ℝ | K < |x|}
    have hB : MeasurableSet B := (isOpen_lt continuous_const continuous_abs).measurableSet
    have hB_prob : (gaussianReal 0 v).real B ≤ 1 / 4 := by
      have heq : (gaussianReal 0 v).real B = P.real ((X t) ⁻¹' B) := by
        rw [← hmap, Measure.real, Measure.real,
          Measure.map_apply_of_aemeasurable (hX'.1.aemeasurable t) hB]
      rw [heq]
      refine (measureReal_mono fun ω hω ↦ ?_).trans hKtail
      exact lt_of_lt_of_le hω
        (le_csSup (isCompact_range (continuous_abs.comp (hcont ω))).bddAbove (mem_range_self t))
    have hpt (x : ℝ) :
        x ^ 2 ≤ K ^ 2 + x ^ 4 / (6 * vt) + (3 / 2) * vt * B.indicator (fun _ ↦ (1 : ℝ)) x := by
      rcases le_or_gt |x| K with hx | hx
      · have hx2 : x ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg x) hx 2
        have hnonneg : 0 ≤ x ^ 4 / (6 * vt) + (3 / 2) * vt * B.indicator (fun _ ↦ (1 : ℝ)) x :=
          add_nonneg (by positivity)
            (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) x))
        linarith
      · have hind : B.indicator (fun _ ↦ (1 : ℝ)) x = 1 := indicator_of_mem hx _
        rw [hind, mul_one]
        have hdiv : x ^ 2 ≤ x ^ 4 / (6 * vt) + (3 / 2) * vt := by
          have h6 : 0 < 6 * vt := by positivity
          rw [div_add' _ _ _ h6.ne', le_div_iff₀ h6]
          nlinarith [sq_nonneg (x ^ 2 - 3 * vt)]
        nlinarith [sq_nonneg K]
    have hint4_val : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * vt ^ 2 := by
      have h4 := integral_sub_pow_four_gaussianReal 0 v
      simpa only [sub_zero, hv_coe] using h4
    have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
      by_contra hni
      have h0 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 0 := integral_undef hni
      linarith [sq_pos_of_pos hpos]
    have hint_ind : Integrable (fun x : ℝ ↦ (3 / 2) * vt * B.indicator (fun _ ↦ (1 : ℝ)) x)
        (gaussianReal 0 v) :=
      ((integrable_indicator_iff hB).mpr
        (integrableOn_const (hs := measure_ne_top _ B))).const_mul ((3 / 2) * vt)
    have hint_rhs : Integrable
        (fun x : ℝ ↦ K ^ 2 + x ^ 4 / (6 * vt) +
          (3 / 2) * vt * B.indicator (fun _ ↦ (1 : ℝ)) x) (gaussianReal 0 v) :=
      ((integrable_const (K ^ 2)).fun_add (hint4.div_const (6 * vt))).fun_add hint_ind
    have hlhs : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = vt := by
      have h2 := integral_sq_gaussianReal 0 v
      simpa only [hv_coe, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        using h2
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
      by_contra hni
      have h0 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = 0 := integral_undef hni
      linarith
    have hle := integral_mono hint2 hint_rhs hpt
    rw [hlhs, integral_add ((integrable_const (K ^ 2)).fun_add (hint4.div_const (6 * vt))) hint_ind,
      integral_add (integrable_const (K ^ 2)) (hint4.div_const (6 * vt)),
      integral_const, probReal_univ, one_smul, integral_div, hint4_val,
      integral_const_mul] at hle
    have hind_val : ∫ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ)) x ∂gaussianReal 0 v =
        (gaussianReal 0 v).real B := by
      simpa [Pi.one_def] using integral_indicator_one (μ := gaussianReal 0 v) hB
    rw [hind_val] at hle
    have hhalf : 3 * vt ^ 2 / (6 * vt) = vt / 2 := by
      field_simp [hpos.ne']; ring
    rw [hhalf] at hle
    have hmul : (3 / 2) * vt * (gaussianReal 0 v).real B ≤ (3 / 8) * vt := by
      nlinarith [hB_prob, hpos]
    linarith

/-- On a compact nonempty pseudo-metric space `T`, the extremal variance
`sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P)` is nonnegative. -/
theorem sSup_range_integral_sq_nonneg_of_centered_isGaussianProcess {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) :
    0 ≤ sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact (integral_nonneg fun _ ↦ sq_nonneg _).trans
    (le_csSup (bddAbove_range_integral_sq_of_centered_isGaussianProcess hX hX_mean hcont)
      (mem_range_self t₀))

/-- Core compact-space approximation lemma along any dense sequence `d : ℕ → T`: proves both
`L¹` integrability of `sSup (Set.range fun t ↦ X t ω)` and monotone convergence of finite-prefix
expected maxima `∫ S_n ∂P → ∫ sSup X ∂P`. -/
private lemma integrable_sSup_and_tendsto_dense {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGP X P)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {d : ℕ → T} (hd : DenseRange d) :
    Integrable (fun ω ↦ sSup (Set.range fun t ↦ X t ω)) P ∧
      Tendsto (fun n : ℕ ↦
        ∫ ω, (Finset.range (n + 1)).sup' (nonempty_range_succ n) (fun k ↦ X (d k) ω) ∂P)
        atTop (𝓝 (∫ ω, sSup (Set.range fun t ↦ X t ω) ∂P)) := by
  have := hX.isProbabilityMeasure
  let S : ℕ → Ω → ℝ := fun n ω ↦
    (Finset.range (n + 1)).sup' (nonempty_range_succ n) fun k ↦ X (d k) ω
  let M : Ω → ℝ := fun ω ↦ sSup (Set.range fun t ↦ X t ω)
  let Z : Ω → ℝ := fun ω ↦ sSup (Set.range fun t ↦ |X t ω|)
  have hXd : IsCenteredGP (X ∘ d) P := hX.comp_right d
  have hS_int (n : ℕ) : Integrable (S n) P :=
    integrable_sup'_of_centered_isGaussianProcess hXd.1 hXd.2 (nonempty_range_succ n)
  obtain ⟨K, _, hKtail⟩ := exists_sup_abs_tail_le_quarter hX hcont
  have hbdd_var := bddAbove_range_integral_sq_of_centered_isGaussianProcess hX.1 hX.2 hcont
  let v₁ : ℝ := max (sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P)) 1
  have hv₁_pos : 0 < v₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hv₁_bound (k : ℕ) : ∫ ω, ((X ∘ d) k ω) ^ 2 ∂P ≤ v₁ :=
    (le_csSup hbdd_var (mem_range_self (d k))).trans (le_max_left _ _)
  let u₀ : ℝ := 2 * Real.sqrt (2 * v₁)
  have hu₀_nonneg : 0 ≤ u₀ := by positivity
  have hexp_half : 2 * Real.exp (-u₀ ^ 2 / (2 * v₁)) ≤ 1 / 2 := by
    have hsq : -u₀ ^ 2 / (2 * v₁) = -4 := by
      dsimp [u₀]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hv₁_pos.ne']; ring
    rw [hsq, Real.exp_neg]
    have he4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hinv : (Real.exp 4)⁻¹ ≤ 1 / 5 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) he4
    linarith
  have hS_mean_bdd (n : ℕ) : ∫ ω, S n ω ∂P ≤ K + u₀ := by
    have hconc : P.real {ω | u₀ ≤ |S n ω - ∫ ω', S n ω' ∂P|} ≤ 1 / 2 :=
      (borell_tis_finset_abs hXd.1 hXd.2 (nonempty_range_succ n)
        (fun k _ ↦ hv₁_bound k) hv₁_pos hu₀_nonneg).trans hexp_half
    have hexists : ∃ ω₀ : Ω, Z ω₀ ≤ K ∧ |S n ω₀ - ∫ ω', S n ω' ∂P| < u₀ := by
      by_contra hnone
      push Not at hnone
      have hcov : Set.univ ⊆ {ω | K < Z ω} ∪ {ω | u₀ ≤ |S n ω - ∫ ω', S n ω' ∂P|} := fun ω _ ↦ by
        rcases le_or_gt (Z ω) K with hZK | hZK
        · exact Or.inr (hnone ω hZK)
        · exact Or.inl hZK
      have h1 : (1 : ℝ) ≤ 1 / 4 + 1 / 2 :=
        calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
          _ ≤ P.real ({ω | K < Z ω} ∪ {ω | u₀ ≤ |S n ω - ∫ ω', S n ω' ∂P|}) :=
              measureReal_mono hcov
          _ ≤ P.real {ω | K < Z ω} + P.real {ω | u₀ ≤ |S n ω - ∫ ω', S n ω' ∂P|} :=
              measureReal_union_le _ _
          _ ≤ 1 / 4 + 1 / 2 := add_le_add hKtail hconc
      norm_num at h1
    obtain ⟨ω₀, hZω₀, hSω₀⟩ := hexists
    have hSn_le_Z : S n ω₀ ≤ Z ω₀ :=
      Finset.sup'_le (nonempty_range_succ n) _ fun k _ ↦
        (le_abs_self _).trans
          (le_csSup (isCompact_range (continuous_abs.comp (hcont ω₀))).bddAbove
            (mem_range_self (d k)))
    linarith [(abs_lt.mp hSω₀).1]
  let W : ℕ → Ω → ℝ := fun n ω ↦ S n ω - X (d 0) ω
  let Wlim : Ω → ℝ := fun ω ↦ M ω - X (d 0) ω
  have hW_nonneg (n : ℕ) (ω : Ω) : 0 ≤ W n ω :=
    sub_nonneg.mpr <| Finset.le_sup' (fun k ↦ X (d k) ω) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  have hW_mono (ω : Ω) : Monotone (fun n ↦ W n ω) :=
    fun m n hmn ↦ sub_le_sub_right (monotone_sup'_dense (fun t ↦ X t ω) d hmn) _
  have hW_tend (ω : Ω) : Tendsto (fun n ↦ W n ω) atTop (𝓝 (Wlim ω)) :=
    (tendsto_sup'_dense_sSup (hcont ω) hd).sub tendsto_const_nhds
  have hWlim_nonneg (ω : Ω) : 0 ≤ Wlim ω :=
    ge_of_tendsto' (hW_tend ω) fun n ↦ hW_nonneg n ω
  have hW_int (n : ℕ) : Integrable (W n) P := (hS_int n).sub (hX.integrable (d 0))
  have hW_mean_bdd (n : ℕ) : ∫ ω, W n ω ∂P ≤ K + u₀ := by
    rw [integral_sub (hS_int n) (hX.integrable (d 0)), hX.integral_eq_zero (d 0), sub_zero]
    exact hS_mean_bdd n
  have hWlim_aesm : AEStronglyMeasurable Wlim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hW_int n).aestronglyMeasurable)
      (.of_forall hW_tend)
  have hWlim_int : Integrable Wlim P := by
    refine ⟨hWlim_aesm, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq (ω : Ω) : ‖Wlim ω‖ₑ = ENNReal.ofReal (Wlim ω) :=
      Real.eNorm_eq_ofReal (hWlim_nonneg ω)
    have hsup_eq (ω : Ω) : ENNReal.ofReal (Wlim ω) = ⨆ n : ℕ, ENNReal.ofReal (W n ω) := by
      have ht1 := (ENNReal.continuous_ofReal.tendsto (Wlim ω)).comp (hW_tend ω)
      have ht2 := tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hW_mono ω hmn)
      exact tendsto_nhds_unique ht1 ht2
    simp_rw [hnorm_eq, hsup_eq]
    have hl := lintegral_iSup' (μ := P) (f := fun n ω ↦ ENNReal.ofReal (W n ω))
      (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hW_int n).aestronglyMeasurable.aemeasurable)
      (.of_forall fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal (hW_mono ω hmn))
    rw [hl]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := K + u₀))
    rw [← ofReal_integral_eq_lintegral_ofReal (hW_int n) (.of_forall (hW_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hW_mean_bdd n)
  have hM_int : Integrable M P := by
    have heq : M = fun ω ↦ Wlim ω + X (d 0) ω := funext fun ω ↦ by simp [Wlim]
    rw [heq]
    exact hWlim_int.add (hX.integrable (d 0))
  have hW_int_tend : Tendsto (fun n ↦ ∫ ω, W n ω ∂P) atTop (𝓝 (∫ ω, Wlim ω ∂P)) :=
    tendsto_integral_of_dominated_convergence Wlim
      (fun n ↦ (hW_int n).aestronglyMeasurable) hWlim_int
      (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg n ω)]
        exact sub_le_sub_right (sup'_dense_le_sSup (hcont ω) d n) _)
      (.of_forall hW_tend)
  have hS_int_tend : Tendsto (fun n ↦ ∫ ω, S n ω ∂P) atTop (𝓝 (∫ ω, M ω ∂P)) := by
    have h1 (n : ℕ) : ∫ ω, S n ω ∂P = ∫ ω, W n ω ∂P := by
      rw [show W n = fun ω ↦ S n ω - X (d 0) ω from rfl,
        integral_sub (hS_int n) (hX.integrable (d 0)), hX.integral_eq_zero (d 0), sub_zero]
    have h2 : ∫ ω, M ω ∂P = ∫ ω, Wlim ω ∂P := by
      rw [show Wlim = fun ω ↦ M ω - X (d 0) ω from rfl,
        integral_sub hM_int (hX.integrable (d 0)), hX.integral_eq_zero (d 0), sub_zero]
    simp_rw [h1, h2]
    exact hW_int_tend
  exact ⟨hM_int, hS_int_tend⟩

/-- For any centered Gaussian process with continuous sample paths on a compact nonempty
pseudo-metric space `T`, `ω ↦ sSup (Set.range fun t ↦ X t ω)` is integrable. -/
theorem integrable_sSup_of_centered_isGaussianProcess {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) :
    Integrable (fun ω ↦ sSup (Set.range fun t ↦ X t ω)) P :=
  (integrable_sSup_and_tendsto_dense ⟨hX, hX_mean⟩ hcont
    (TopologicalSpace.denseRange_denseSeq T)).1

/-- For any centered Gaussian process with continuous sample paths on a compact nonempty
pseudo-metric space `T`, `ω ↦ ⨆ t : T, X t ω` is integrable. -/
theorem integrable_iSup_of_centered_isGaussianProcess {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) :
    Integrable (fun ω ↦ ⨆ t : T, X t ω) P := by
  simpa only [← sSup_range] using
    integrable_sSup_of_centered_isGaussianProcess hX hX_mean hcont

/-- **Borell–TIS strict upper-tail inequality on compact pseudo-metric spaces (`vSq`-bound form)**:
if `∀ t, ∫ (X t) ^ 2 ∂P ≤ vSq` with `0 < vSq`, then for all `0 ≤ u`,
`P.real {ω | ∫ sSup X + u < sSup X ω} ≤ exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_sSup_lt_of_le {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {vSq : ℝ}
    (hvSq : ∀ t : T, ∫ ω, (X t ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', sSup (Set.range fun t ↦ X t ω') ∂P + u <
        sSup (Set.range fun t ↦ X t ω)} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  have hX' : IsCenteredGP X P := ⟨hX, hX_mean⟩
  have := hX'.isProbabilityMeasure
  let d : ℕ → T := TopologicalSpace.denseSeq T
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq T
  have hM_int := integrable_sSup_of_centered_isGaussianProcess hX hX_mean hcont
  let S : ℕ → Ω → ℝ := fun n ω ↦
    (Finset.range (n + 1)).sup' (nonempty_range_succ n) fun k ↦ X (d k) ω
  let M : Ω → ℝ := fun ω ↦ sSup (Set.range fun t ↦ X t ω)
  let μ : ℝ := ∫ ω', M ω' ∂P
  let E : ℕ → Set Ω := fun n ↦ {ω | μ + u < S n ω}
  have hE_mono : Monotone E := fun m n hmn ω hω ↦
    lt_of_lt_of_le hω (monotone_sup'_dense (fun t ↦ X t ω) d hmn)
  have hE_union : (⋃ n : ℕ, E n) = {ω | μ + u < M ω} := by
    ext ω
    simp only [mem_iUnion, E, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le hn (sup'_dense_le_sSup (hcont ω) d n), fun h ↦ ?_⟩
    exact ((tendsto_sup'_dense_sSup (hcont ω) hd).eventually (Ioi_mem_nhds h)).exists
  have hE_bound (n : ℕ) : P (E n) ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * vSq))) := by
    have hXd : IsCenteredGP (X ∘ d) P := hX'.comp_right d
    have hSn_int : Integrable (S n) P :=
      integrable_sup'_of_centered_isGaussianProcess hXd.1 hXd.2 (nonempty_range_succ n)
    have hmean_le : ∫ ω', S n ω' ∂P ≤ μ :=
      integral_mono hSn_int hM_int fun ω ↦ sup'_dense_le_sSup (hcont ω) d n
    have hsub : E n ⊆ {ω | ∫ ω', S n ω' ∂P + u ≤ S n ω} := fun ω hω ↦ by
      simp only [E, mem_ofPred_eq] at hω ⊢
      linarith
    have hfin := borell_tis_finset_le hXd.1 hXd.2 (nonempty_range_succ n)
      (fun k _ ↦ hvSq (d k)) hv hu
    have hreal : P.real (E n) ≤ Real.exp (-u ^ 2 / (2 * vSq)) :=
      (measureReal_mono hsub).trans hfin
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (E n))]
    exact ENNReal.ofReal_le_ofReal hreal
  have htend := tendsto_measure_iUnion_atTop (μ := P) hE_mono
  rw [hE_union] at htend
  have hlim : P {ω | μ + u < M ω} ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * vSq))) :=
    le_of_tendsto htend (.of_forall hE_bound)
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

private lemma tendsto_exp_sub_inv_add_two (u vSq : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.exp (-((1 - ((k : ℝ) + 2)⁻¹) * u) ^ 2 / (2 * vSq))) atTop
      (𝓝 (Real.exp (-u ^ 2 / (2 * vSq)))) := by
  have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * u) atTop (𝓝 u) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const u
  exact Real.continuous_exp.continuousAt.tendsto.comp (((hu.pow 2).neg).div_const (2 * vSq))

/-- **Borell–TIS upper-tail inequality on compact pseudo-metric spaces (`vSq`-bound form)**:
if `∀ t, ∫ (X t) ^ 2 ∂P ≤ vSq` with `0 < vSq`, then for all `0 ≤ u`,
`P.real {ω | ∫ sSup X + u ≤ sSup X ω} ≤ exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_sSup_of_le {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {vSq : ℝ}
    (hvSq : ∀ t : T, ∫ ω, (X t ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', sSup (Set.range fun t ↦ X t ω') ∂P + u ≤
        sSup (Set.range fun t ↦ X t ω)} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  have := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · let uSeq : ℕ → ℝ := fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) * u
    have huSeq_nonneg (k : ℕ) : 0 ≤ uSeq k := mul_nonneg
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
      hu_pos.le
    have huSeq_lt (k : ℕ) : uSeq k < u := by
      have hpos : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
      dsimp [uSeq]; nlinarith
    refine ge_of_tendsto' (tendsto_exp_sub_inv_add_two u vSq) fun k ↦ ?_
    exact (measureReal_mono fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      linarith [huSeq_lt k]).trans
      (borell_tis_sSup_lt_of_le hX hX_mean hcont hvSq hv (huSeq_nonneg k))

private lemma borell_tis_sSup_lower_of_le {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsCenteredGP X P)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {vSq : ℝ}
    (hvSq : ∀ t : T, ∫ ω, (X t ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | sSup (Set.range fun t ↦ X t ω) ≤
        ∫ ω', sSup (Set.range fun t ↦ X t ω') ∂P - u} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  have := hX.isProbabilityMeasure
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · let d : ℕ → T := TopologicalSpace.denseSeq T
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq T
    have hmean_tend := (integrable_sSup_and_tendsto_dense hX hcont hd).2
    let S : ℕ → Ω → ℝ := fun n ω ↦
      (Finset.range (n + 1)).sup' (nonempty_range_succ n) fun k ↦ X (d k) ω
    let M : Ω → ℝ := fun ω ↦ sSup (Set.range fun t ↦ X t ω)
    let μ : ℝ := ∫ ω', M ω' ∂P
    let uSeq : ℕ → ℝ := fun k ↦ (1 - ((k : ℝ) + 2)⁻¹) * u
    refine ge_of_tendsto' (tendsto_exp_sub_inv_add_two u vSq) fun k ↦ ?_
    let ε : ℝ := ((k : ℝ) + 2)⁻¹ * u
    have hε : 0 < ε := mul_pos (by positivity) hu_pos
    have huSeq_nonneg : 0 ≤ uSeq k := mul_nonneg
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
      hu_pos.le
    obtain ⟨N, hN⟩ := (hmean_tend.eventually (Ioi_mem_nhds (sub_lt_self μ hε))).exists
    have hsub : {ω | M ω ≤ μ - u} ⊆ {ω | S N ω ≤ ∫ ω', S N ω' ∂P - uSeq k} := fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω hN ⊢
      have hSM : S N ω ≤ M ω := sup'_dense_le_sSup (hcont ω) d N
      have heq : uSeq k + ε = u := by dsimp [uSeq, ε]; ring
      linarith
    exact (measureReal_mono hsub).trans
      (borell_tis_finset_lower_le (hX.comp_right d) (nonempty_range_succ N)
        (fun j _ ↦ hvSq (d j)) hv huSeq_nonneg)

/-- **Two-sided Borell–TIS concentration on compact pseudo-metric spaces (`vSq`-bound form)**:
if `∀ t, ∫ (X t) ^ 2 ∂P ≤ vSq` with `0 < vSq`, then for all `0 ≤ u`,
`P.real {ω | u ≤ |sSup X ω - ∫ sSup X|} ≤ 2 * exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_sSup_abs_of_le {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {vSq : ℝ}
    (hvSq : ∀ t : T, ∫ ω, (X t ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |sSup (Set.range fun t ↦ X t ω) -
        ∫ ω', sSup (Set.range fun t ↦ X t ω') ∂P|} ≤
      2 * Real.exp (-u ^ 2 / (2 * vSq)) := by
  have := hX.isProbabilityMeasure
  let M : Ω → ℝ := fun ω ↦ sSup (Set.range fun t ↦ X t ω)
  let μ : ℝ := ∫ ω', M ω' ∂P
  have hsub : {ω | u ≤ |M ω - μ|} ⊆ {ω | μ + u ≤ M ω} ∪ {ω | M ω ≤ μ - u} := fun ω hω ↦ by
    rw [mem_ofPred_eq, le_abs'] at hω
    exact hω.elim (fun h ↦ Or.inr (by simp only [mem_ofPred_eq]; linarith))
      (fun h ↦ Or.inl (by simp only [mem_ofPred_eq]; linarith))
  calc P.real {ω | u ≤ |M ω - μ|}
      ≤ P.real {ω | μ + u ≤ M ω} + P.real {ω | M ω ≤ μ - u} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-u ^ 2 / (2 * vSq)) + Real.exp (-u ^ 2 / (2 * vSq)) :=
        add_le_add (borell_tis_sSup_of_le hX hX_mean hcont hvSq hv hu)
          (borell_tis_sSup_lower_of_le ⟨hX, hX_mean⟩ hcont hvSq hv hu)
    _ = 2 * Real.exp (-u ^ 2 / (2 * vSq)) := by ring

/-- **Borell–TIS strict upper-tail inequality on compact pseudo-metric spaces (`iSup` form,
general variance bound)**. -/
theorem borell_tis_iSup_lt_of_le {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω) {vSq : ℝ}
    (hvSq : ∀ t : T, ∫ ω, (X t ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', (⨆ t : T, X t ω') ∂P + u < ⨆ t : T, X t ω} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  simpa only [← sSup_range] using borell_tis_sSup_lt_of_le hX hX_mean hcont hvSq hv hu

/-- **Borell–TIS upper-tail inequality on compact pseudo-metric spaces (`iSup` form, general
variance bound)**. -/
theorem borell_tis_iSup_of_le {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω) {vSq : ℝ}
    (hvSq : ∀ t : T, ∫ ω, (X t ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', (⨆ t : T, X t ω') ∂P + u ≤ ⨆ t : T, X t ω} ≤
      Real.exp (-u ^ 2 / (2 * vSq)) := by
  simpa only [← sSup_range] using borell_tis_sSup_of_le hX hX_mean hcont hvSq hv hu

/-- **Two-sided Borell–TIS concentration on compact pseudo-metric spaces (`iSup` form, general
variance bound)**. -/
theorem borell_tis_iSup_abs_of_le {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω) {vSq : ℝ}
    (hvSq : ∀ t : T, ∫ ω, (X t ω) ^ 2 ∂P ≤ vSq) (hv : 0 < vSq) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |(⨆ t : T, X t ω) - ∫ ω', (⨆ t : T, X t ω') ∂P|} ≤
      2 * Real.exp (-u ^ 2 / (2 * vSq)) := by
  simpa only [← sSup_range] using borell_tis_sSup_abs_of_le hX hX_mean hcont hvSq hv hu

/-- **Borell–TIS concentration inequality (`sSup` extremal-variance `≤` form)**: for a continuous
centered Gaussian process `X` on a compact nonempty pseudo-metric space `T` with positive extremal
variance `vSq = sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P) > 0` and any `0 ≤ u`,
`P.real {ω | ∫ sSup X + u ≤ sSup X ω} ≤ exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_sSup {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hv : 0 < sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', sSup (Set.range fun t ↦ X t ω') ∂P + u ≤
        sSup (Set.range fun t ↦ X t ω)} ≤
      Real.exp (-u ^ 2 / (2 * sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P))) :=
  borell_tis_sSup_of_le hX hX_mean hcont
    (fun t ↦ le_csSup (bddAbove_range_integral_sq_of_centered_isGaussianProcess hX hX_mean hcont)
      (mem_range_self t)) hv hu

/-- **Borell–TIS concentration inequality (`sSup` extremal-variance `<` form)**: for `0 < vSq` and
`0 ≤ u`, `P.real {ω | ∫ sSup X + u < sSup X ω} ≤ exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_sSup_lt {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hv : 0 < sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', sSup (Set.range fun t ↦ X t ω') ∂P + u <
        sSup (Set.range fun t ↦ X t ω)} ≤
      Real.exp (-u ^ 2 / (2 * sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P))) :=
  borell_tis_sSup_lt_of_le hX hX_mean hcont
    (fun t ↦ le_csSup (bddAbove_range_integral_sq_of_centered_isGaussianProcess hX hX_mean hcont)
      (mem_range_self t)) hv hu

/-- **Two-sided Borell–TIS concentration inequality (`sSup` extremal-variance form)**: for
`0 < vSq` and `0 ≤ u`, `P.real {ω | u ≤ |sSup X ω - ∫ sSup X|} ≤ 2 * exp (-u ^ 2 / (2 * vSq))`. -/
theorem borell_tis_sSup_abs {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hv : 0 < sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P)) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |sSup (Set.range fun t ↦ X t ω) -
        ∫ ω', sSup (Set.range fun t ↦ X t ω') ∂P|} ≤
      2 * Real.exp (-u ^ 2 / (2 * sSup (Set.range fun t : T ↦ ∫ ω, (X t ω) ^ 2 ∂P))) :=
  borell_tis_sSup_abs_of_le hX hX_mean hcont
    (fun t ↦ le_csSup (bddAbove_range_integral_sq_of_centered_isGaussianProcess hX hX_mean hcont)
      (mem_range_self t)) hv hu

/-- **Borell–TIS concentration inequality (`iSup` extremal-variance `≤` form)**. -/
theorem borell_tis_iSup {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hv : 0 < ⨆ t : T, ∫ ω, (X t ω) ^ 2 ∂P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', (⨆ t : T, X t ω') ∂P + u ≤ ⨆ t : T, X t ω} ≤
      Real.exp (-u ^ 2 / (2 * ⨆ t : T, ∫ ω, (X t ω) ^ 2 ∂P)) := by
  rw [← sSup_range] at hv; simpa only [← sSup_range] using borell_tis_sSup hX hX_mean hcont hv hu

/-- **Borell–TIS concentration inequality (`iSup` extremal-variance `<` form)**. -/
theorem borell_tis_iSup_lt {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hv : 0 < ⨆ t : T, ∫ ω, (X t ω) ^ 2 ∂P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∫ ω', (⨆ t : T, X t ω') ∂P + u < ⨆ t : T, X t ω} ≤
      Real.exp (-u ^ 2 / (2 * ⨆ t : T, ∫ ω, (X t ω) ^ 2 ∂P)) := by
  rw [← sSup_range] at hv; simpa only [← sSup_range] using borell_tis_sSup_lt hX hX_mean hcont hv hu

/-- **Two-sided Borell–TIS concentration inequality (`iSup` extremal-variance form)**. -/
theorem borell_tis_iSup_abs {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X : T → Ω → ℝ} {P : Measure Ω} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hv : 0 < ⨆ t : T, ∫ ω, (X t ω) ^ 2 ∂P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |(⨆ t : T, X t ω) - ∫ ω', (⨆ t : T, X t ω') ∂P|} ≤
      2 * Real.exp (-u ^ 2 / (2 * ⨆ t : T, ∫ ω, (X t ω) ^ 2 ∂P)) := by
  rw [← sSup_range] at hv
  simpa only [← sSup_range] using borell_tis_sSup_abs hX hX_mean hcont hv hu

/-- **Sudakov–Fernique Gaussian comparison inequality on compact pseudo-metric spaces (`sSup` form,
two probability spaces)**: if `X` on `(Ω₁, P₁)` and `Y` on `(Ω₂, P₂)` are centered Gaussian
processes with continuous sample paths on a compact nonempty pseudo-metric space `T` satisfying
`∫ (X t - X u) ^ 2 ∂P₁ ≤ ∫ (Y t - Y u) ^ 2 ∂P₂` for all `t, u : T`, then
`∫ sSup X ∂P₁ ≤ ∫ sSup Y ∂P₂`. -/
theorem sudakov_fernique_sSup {T Ω₁ Ω₂ : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {X : T → Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y : T → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hX : IsGaussianProcess X P₁) (hX_mean : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hY : IsGaussianProcess Y P₂) (hY_mean : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hX_cont : ∀ ω, Continuous fun t ↦ X t ω) (hY_cont : ∀ ω, Continuous fun t ↦ Y t ω)
    (hcomp : ∀ t u : T,
      ∫ ω, (X t ω - X u ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y t ω - Y u ω) ^ 2 ∂P₂) :
    ∫ ω, sSup (Set.range fun t ↦ X t ω) ∂P₁ ≤
      ∫ ω, sSup (Set.range fun t ↦ Y t ω) ∂P₂ := by
  let d : ℕ → T := TopologicalSpace.denseSeq T
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq T
  have hX_lim := (integrable_sSup_and_tendsto_dense ⟨hX, hX_mean⟩ hX_cont hd).2
  have hY_lim := (integrable_sSup_and_tendsto_dense ⟨hY, hY_mean⟩ hY_cont hd).2
  exact le_of_tendsto_of_tendsto' hX_lim hY_lim fun n ↦
    sudakov_fernique_finset (hX.comp_right d) (fun k ↦ hX_mean (d k))
      (hY.comp_right d) (fun k ↦ hY_mean (d k)) (nonempty_range_succ n)
      fun i _ j _ ↦ hcomp (d i) (d j)

/-- **Sudakov–Fernique Gaussian comparison inequality on compact pseudo-metric spaces (`iSup` form,
two probability spaces)**. -/
theorem sudakov_fernique_iSup {T Ω₁ Ω₂ : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {X : T → Ω₁ → ℝ} {P₁ : Measure Ω₁} {Y : T → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hX : IsGaussianProcess X P₁) (hX_mean : ∀ t, ∫ ω, X t ω ∂P₁ = 0)
    (hY : IsGaussianProcess Y P₂) (hY_mean : ∀ t, ∫ ω, Y t ω ∂P₂ = 0)
    (hX_cont : ∀ ω, Continuous fun t ↦ X t ω) (hY_cont : ∀ ω, Continuous fun t ↦ Y t ω)
    (hcomp : ∀ t u : T,
      ∫ ω, (X t ω - X u ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y t ω - Y u ω) ^ 2 ∂P₂) :
    ∫ ω, (⨆ t : T, X t ω) ∂P₁ ≤ ∫ ω, (⨆ t : T, Y t ω) ∂P₂ := by
  simpa only [← sSup_range] using
    sudakov_fernique_sSup hX hX_mean hY hY_mean hX_cont hY_cont hcomp

/-- Same-probability-space specialization of `ProbabilityTheory.sudakov_fernique_sSup`. -/
theorem sudakov_fernique_sSup_same {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X Y : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hY : IsGaussianProcess Y P) (hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hX_cont : ∀ ω, Continuous fun t ↦ X t ω) (hY_cont : ∀ ω, Continuous fun t ↦ Y t ω)
    (hcomp : ∀ t u : T,
      ∫ ω, (X t ω - X u ω) ^ 2 ∂P ≤ ∫ ω, (Y t ω - Y u ω) ^ 2 ∂P) :
    ∫ ω, sSup (Set.range fun t ↦ X t ω) ∂P ≤
      ∫ ω, sSup (Set.range fun t ↦ Y t ω) ∂P :=
  sudakov_fernique_sSup hX hX_mean hY hY_mean hX_cont hY_cont hcomp

/-- Same-probability-space specialization of `ProbabilityTheory.sudakov_fernique_iSup`. -/
theorem sudakov_fernique_iSup_same {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {X Y : T → Ω → ℝ} {P : Measure Ω}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hY : IsGaussianProcess Y P) (hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hX_cont : ∀ ω, Continuous fun t ↦ X t ω) (hY_cont : ∀ ω, Continuous fun t ↦ Y t ω)
    (hcomp : ∀ t u : T,
      ∫ ω, (X t ω - X u ω) ^ 2 ∂P ≤ ∫ ω, (Y t ω - Y u ω) ^ 2 ∂P) :
    ∫ ω, (⨆ t : T, X t ω) ∂P ≤ ∫ ω, (⨆ t : T, Y t ω) ∂P :=
  sudakov_fernique_iSup hX hX_mean hY hY_mean hX_cont hY_cont hcomp

end CompactSpace

/-! ### 4. Benchmark and Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Single-point (`T = Unit`) standard Gaussian benchmark**: `X _ x = x` under `gaussianReal 0 1`
is a centered Gaussian process with continuous sample paths, extremal variance `1`, zero expected
supremum, and Borell–TIS upper tail `≤ exp (-u ^ 2 / 2)` for all `0 ≤ u`. -/
theorem borell_tis_unit_gaussianReal :
    let X : Unit → ℝ → ℝ := fun _ x ↦ x
    let P : Measure ℝ := gaussianReal 0 1
    IsGaussianProcess X P ∧
      (∀ t : Unit, ∫ x, X t x ∂P = 0) ∧
      sSup (Set.range fun t : Unit ↦ ∫ x, (X t x) ^ 2 ∂P) = 1 ∧
      ∫ x, sSup (Set.range fun t : Unit ↦ X t x) ∂P = 0 ∧
      ∀ u : ℝ, 0 ≤ u →
        P.real {x | u ≤ sSup (Set.range fun t : Unit ↦ X t x)} ≤ Real.exp (-u ^ 2 / 2) := by
  intro X P
  have hX : IsGaussianProcess X P := by
    refine ⟨fun I ↦ ?_⟩
    let L : ℝ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    have heq : (fun x : ℝ ↦ I.restrict (X · x)) = L := by ext x i; rfl
    rw [heq]
    exact (IsGaussian.hasGaussianLaw_id (μ := P)).map L
  have hX_mean : ∀ t : Unit, ∫ x, X t x ∂P = 0 := fun _ ↦ by simp [X, P]
  have hsup_eq (x : ℝ) : sSup (Set.range fun t : Unit ↦ X t x) = x := by
    have hr : (Set.range fun t : Unit ↦ X t x) = {x} := by ext y; simp [X]
    rw [hr, csSup_singleton]
  have hvar : sSup (Set.range fun t : Unit ↦ ∫ x, (X t x) ^ 2 ∂P) = 1 := by
    have hr : (Set.range fun t : Unit ↦ ∫ x, (X t x) ^ 2 ∂P) = {1} := by
      ext y
      simp only [mem_range, exists_const, mem_singleton_iff, X, P]
      have hsq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
      rw [hsq]
      exact eq_comm
    rw [hr, csSup_singleton]
  have hmean : ∫ x, sSup (Set.range fun t : Unit ↦ X t x) ∂P = 0 := by
    simp_rw [hsup_eq]
    simp [P]
  refine ⟨hX, hX_mean, hvar, hmean, fun u hu ↦ ?_⟩
  have hbt := borell_tis_sSup hX hX_mean (fun _ ↦ continuous_const)
    (by rw [hvar]; exact zero_lt_one) hu
  simpa only [hmean, zero_add, hvar, mul_one] using hbt

/-- **Necessity of centeredness in Sudakov–Fernique (general shift obstruction)**: adding any
constant `c > 0` to a continuous centered Gaussian process `Y` on a compact nonempty pseudo-metric
space `T` preserves `IsGaussianProcess`, sample-path continuity, and all increment second moments
`∫ (X t - X u) ^ 2 = ∫ (Y t - Y u) ^ 2`, yet strictly reverses the Sudakov–Fernique bound
(`∫ sSup Y < ∫ sSup X = ∫ sSup Y + c`). -/
theorem sudakov_fernique_shift_gt {T Ω : Type*}
    [PseudoMetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace Ω]
    {Y : T → Ω → ℝ} {P : Measure Ω}
    (hY : IsGaussianProcess Y P) (hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0)
    (hY_cont : ∀ ω, Continuous fun t ↦ Y t ω) {c : ℝ} (hc : 0 < c) :
    let X : T → Ω → ℝ := fun t ω ↦ Y t ω + c
    IsGaussianProcess X P ∧
      (∀ ω, Continuous fun t ↦ X t ω) ∧
      (∀ t u : T, ∫ ω, (X t ω - X u ω) ^ 2 ∂P = ∫ ω, (Y t ω - Y u ω) ^ 2 ∂P) ∧
      ∫ ω, sSup (Set.range fun t ↦ X t ω) ∂P =
        ∫ ω, sSup (Set.range fun t ↦ Y t ω) ∂P + c ∧
      ∫ ω, sSup (Set.range fun t ↦ Y t ω) ∂P <
        ∫ ω, sSup (Set.range fun t ↦ X t ω) ∂P := by
  intro X
  have := hY.isProbabilityMeasure
  have hX_gp : IsGaussianProcess X P := by
    refine ⟨fun I ↦ ?_⟩
    have hYI : HasGaussianLaw (fun ω ↦ I.restrict (Y · ω)) P := hY.hasGaussianLaw I
    let cVec : I → ℝ := fun _ ↦ c
    have heq : (fun ω ↦ I.restrict (X · ω)) = (fun z : I → ℝ ↦ z + cVec) ∘
        (fun ω ↦ I.restrict (Y · ω)) := by
      ext ω i; simp [X, cVec]
    have hmeas_add : Measurable (fun z : I → ℝ ↦ z + cVec) := by fun_prop
    refine ⟨by rw [heq]; exact hmeas_add.comp_aemeasurable hYI.aemeasurable, ?_⟩
    have : IsGaussian (P.map (fun ω ↦ I.restrict (Y · ω))) := hYI.isGaussian_map
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable hmeas_add.aemeasurable hYI.aemeasurable]
    infer_instance
  have hX_cont (ω : Ω) : Continuous fun t ↦ X t ω := (hY_cont ω).add continuous_const
  have hinc (t u : T) : ∫ ω, (X t ω - X u ω) ^ 2 ∂P = ∫ ω, (Y t ω - Y u ω) ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp [X]; ring)
  have hsup_shift (ω : Ω) :
      sSup (Set.range fun t ↦ X t ω) = sSup (Set.range fun t ↦ Y t ω) + c := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hY_cont ω).continuousOn
    have hmaxY : sSup (Set.range fun t ↦ Y t ω) = Y t₀ ω :=
      le_antisymm
        (csSup_le (range_nonempty _) (forall_mem_range.mpr fun t ↦ ht₀ (mem_univ t)))
        (le_csSup (isCompact_range (hY_cont ω)).bddAbove (mem_range_self t₀))
    have hmaxX : sSup (Set.range fun t ↦ X t ω) = Y t₀ ω + c :=
      le_antisymm
        (csSup_le (range_nonempty _)
          (forall_mem_range.mpr fun t ↦ add_le_add (ht₀ (mem_univ t)) le_rfl))
        (le_csSup (isCompact_range (hX_cont ω)).bddAbove (mem_range_self t₀))
    rw [hmaxX, hmaxY]
  have hY_int := integrable_sSup_of_centered_isGaussianProcess hY hY_mean hY_cont
  have hmean_eq : ∫ ω, sSup (Set.range fun t ↦ X t ω) ∂P =
      ∫ ω, sSup (Set.range fun t ↦ Y t ω) ∂P + c := by
    simp_rw [hsup_shift]
    rw [integral_add hY_int (integrable_const c), integral_const, probReal_univ, one_smul]
  exact ⟨hX_gp, hX_cont, hinc, hmean_eq, by linarith⟩

/-- **Concrete `[0, 1]` uncentered counterexample to Sudakov–Fernique**: on the compact interval
`T = Set.Icc (0 : ℝ) 1` under `P = Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)`,
`Y t ω = t * ω 0 + (1 - t) * ω 1` is a continuous centered Gaussian process and
`X t ω = Y t ω + 1` is a continuous uncentered Gaussian process with identical increment second
moments, yet `∫ sSup Y ∂P < ∫ sSup X ∂P`. -/
theorem sudakov_fernique_uncentered_counterexample :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let Y : Set.Icc (0 : ℝ) 1 → (Fin 2 → ℝ) → ℝ :=
      fun t ω ↦ (t : ℝ) * ω 0 + (1 - (t : ℝ)) * ω 1
    let X : Set.Icc (0 : ℝ) 1 → (Fin 2 → ℝ) → ℝ := fun t ω ↦ Y t ω + 1
    IsGaussianProcess X P ∧
      IsGaussianProcess Y P ∧
      (∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, Y t ω ∂P = 0) ∧
      (∀ t u : Set.Icc (0 : ℝ) 1,
        ∫ ω, (X t ω - X u ω) ^ 2 ∂P = ∫ ω, (Y t ω - Y u ω) ^ 2 ∂P) ∧
      ∫ ω, sSup (Set.range fun t ↦ Y t ω) ∂P < ∫ ω, sSup (Set.range fun t ↦ X t ω) ∂P := by
  intro P Y X
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hY_gp : IsGaussianProcess Y P := by
    have hlin := isGaussianProcess_linear_pi_gaussianReal
      (T := Set.Icc (0 : ℝ) 1) (ι := Fin 2)
      (fun t a ↦ if a = 0 then (t : ℝ) else 1 - (t : ℝ)) 1
    convert hlin using 1
    ext t ω
    simp [Y, Fin.sum_univ_two]
  have hY_mean : ∀ t : Set.Icc (0 : ℝ) 1, ∫ ω, Y t ω ∂P = 0 := by
    intro t
    have hlin := integral_linear_pi_gaussianReal
      (T := Set.Icc (0 : ℝ) 1) (ι := Fin 2)
      (fun t a ↦ if a = 0 then (t : ℝ) else 1 - (t : ℝ)) 1 t
    convert hlin using 2
    ext ω
    simp [Y, Fin.sum_univ_two]
  have hY_cont (ω : Fin 2 → ℝ) : Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ Y t ω := by
    dsimp [Y]
    fun_prop
  obtain ⟨hX_gp, -, hinc, -, hlt⟩ := sudakov_fernique_shift_gt hY_gp hY_mean hY_cont zero_lt_one
  exact ⟨hX_gp, hY_gp, hY_mean, hinc, hlt⟩

end SharpnessWitnesses

end ProbabilityTheory
