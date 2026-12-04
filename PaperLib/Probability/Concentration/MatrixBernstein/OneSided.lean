module

public import PaperLib.Probability.Concentration.LeverageScoreSampling
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import PaperLib.Analysis.Matrix.LiebConcavity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# One-Sided Matrix Bernstein Inequalities over $\mathbb{R}$ and $\mathbb{C}$

For square matrices `Matrix d d 𝕜` over an `RCLike` scalar field `𝕜` ($\mathbb{R}$ or $\mathbb{C}$)
under `Matrix.Norms.L2Operator` and `MatrixOrder`, this module proves Tropp's ambient-dimension
one-sided Matrix Bernstein theory:

1. **Largest eigenvalue (`Matrix.hermitianLambdaMax`)**: totalized via `IsHermitian.eigenvalues₀` on
   nonempty Hermitian matrices (`0` otherwise), bridges to `Matrix.lambdaMax` over `ℝ` and
   `IsHermitian.maxEigenvalue`, Loewner equivalence `A.hermitianLambdaMax ≤ t ↔ A ≤ t • 1`,
   nonnegative scaling, PSD norm identity, `‖A‖ = max A.hermitianLambdaMax (-A).hermitianLambdaMax`,
   Weyl subadditivity and perturbation, continuity on the Hermitian subspace, and Borel
   measurability of `{A | A.IsHermitian ∧ s ≤ A.hermitianLambdaMax}`.
2. **One-sided scalar and operator Bernstein MGF bounds**: scalar bound
   `exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * T / 3))) * x ^ 2` for `x ≤ T`, `0 ≤ T`,
   `0 ≤ θ`, `θ * T < 3`, operator CFC lift under `X.hermitianLambdaMax ≤ T`, and closed-ball
   indicator truncation / dominated convergence / Fatou extension of iterated Lieb concavity
   (`Matrix.integral_re_trace_exp_add_le`, `Matrix.integral_re_trace_exp_add_sum_le`) to centered
   `L²` independent Hermitian summands bounded only above (`(Z i ω).hermitianLambdaMax ≤ T` a.e.).
3. **Tropp's one-sided Matrix Bernstein tail inequalities and regimes**: `Measure.real` and
   `ENNReal` upper-tail bounds (handling `σ_sq = 0` uniformly via `σ_sq + ε → σ_sq`), sub-Gaussian
   (`s ≤ σ_sq / T`) and sub-exponential (`σ_sq / T ≤ s`) regimes, and two-sided operator-norm tail.
4. **Witnesses**: `2 × 2` complex Pauli-$Y$ Rademacher witness (`1 / 2 ≤ 2 * exp (-3 / 8)`) and
   `Fin 11` asymmetric `(-10, +1)` vs `(+10, -1)` separation and sharpness witness
   (`1 / 11 > exp (-15 / 4)`).

## Main declarations

* `Matrix.hermitianLambdaMax`, `Matrix.hermitianLambdaMax_def`,
  `Matrix.IsHermitian.hermitianLambdaMax_eq_eigenvalues₀`,
  `Matrix.IsHermitian.hermitianLambdaMax_eq_maxEigenvalue`,
  `Matrix.hermitianLambdaMax_of_not_isHermitian`, `Matrix.hermitianLambdaMax_empty`,
  `Matrix.hermitianLambdaMax_zero`, `Matrix.hermitianLambdaMax_one`,
  `Matrix.hermitianLambdaMax_real_eq_lambdaMax`,
  `Matrix.IsHermitian.le_hermitianLambdaMax_eigenvalues`,
  `Matrix.IsHermitian.exists_eigenvalues_eq_hermitianLambdaMax`,
  `Matrix.IsHermitian.hermitianLambdaMax_le_iff_le_smul_one`,
  `Matrix.IsHermitian.hermitianLambdaMax_smul_of_nonneg`,
  `Matrix.PosSemidef.hermitianLambdaMax_eq_norm`, `Matrix.PosSemidef.hermitianLambdaMax_nonneg`,
  `Matrix.IsHermitian.l2_opNorm_eq_max_hermitianLambdaMax`,
  `Matrix.IsHermitian.hermitianLambdaMax_le_norm`,
  `Matrix.IsHermitian.norm_le_iff_hermitianLambdaMax_le`,
  `Matrix.IsHermitian.hermitianLambdaMax_add_le`,
  `Matrix.IsHermitian.abs_hermitianLambdaMax_sub_le_norm`, `Matrix.continuousOn_hermitianLambdaMax`,
  `Matrix.isClosed_isHermitian_and_le_hermitianLambdaMax`,
  `Matrix.measurableSet_isHermitian_and_le_hermitianLambdaMax`
* `Matrix.real_exp_le_one_add_add_sq_of_le`,
  `Matrix.exp_smul_le_one_add_add_sq_of_hermitianLambdaMax_le`,
  `Matrix.integrable_re_trace_exp_sum_of_hermitianLambdaMax_le`,
  `Matrix.integral_re_trace_exp_sum_le_re_trace_exp_of_hermitianLambdaMax_le`,
  `Matrix.integral_re_trace_exp_sum_le_of_hermitianLambdaMax_le`
* `Matrix.probReal_hermitianLambdaMax_sum_ge_le`, `Matrix.measure_hermitianLambdaMax_sum_ge_le`,
  `Matrix.probReal_hermitianLambdaMax_sum_ge_le_subgaussian`,
  `Matrix.probReal_hermitianLambdaMax_sum_ge_le_subexponential`,
  `Matrix.probReal_norm_sum_ge_le_of_norm_le`
* `Matrix.onesided_matrix_bernstein_pauliY_witness`,
  `Matrix.onesided_strict_asymmetric_witness_and_sharpness`
-/

public section
noncomputable section

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace Matrix

private lemma isHermitian_smul_real {𝕜 d : Type*} [RCLike 𝕜] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]

private lemma isHermitian_finsetSum_rclike {𝕜 d ι : Type*} [RCLike 𝕜] {s : Finset ι}
    {f : ι → Matrix d d 𝕜} (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHermitian_zero hf

private lemma continuous_re_trace_rclike {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] :
    Continuous (fun M : Matrix d d 𝕜 ↦ RCLike.re M.trace) :=
  RCLike.continuous_re.comp (show Continuous fun M : Matrix d d 𝕜 ↦ ∑ i : d, M i i by fun_prop)

private lemma aemeasurable_finsetSum_rclike {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Finite d]
    [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → Matrix d d 𝕜}
    (hZm : ∀ i, AEMeasurable (Z i) μ) (s : Finset ι) :
    AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact aemeasurable_const
  | @insert a s' ha ih => simp_rw [Finset.sum_insert ha]; exact (hZm a).add ih

private lemma posSemidef_sq_of_isHermitian {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {M : Matrix d d 𝕜} (hM : M.IsHermitian) : (M ^ 2).PosSemidef := by
  rw [show M ^ 2 = Mᴴ * M by rw [sq, hM.eq]]; exact posSemidef_conjTranspose_mul_self M

/-! ### 1. Largest Eigenvalue of Hermitian Matrices (`Matrix.hermitianLambdaMax`) -/

section HermitianLambdaMax
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Largest real eigenvalue of `A : Matrix d d 𝕜` (`hA.eigenvalues₀ 0` when `d` is nonempty and
`A` is Hermitian, and `0` otherwise). -/
def hermitianLambdaMax (A : Matrix d d 𝕜) : ℝ :=
  if h : 0 < Fintype.card d then
    @dite ℝ A.IsHermitian (Classical.propDecidable _) (fun hA ↦ hA.eigenvalues₀ ⟨0, h⟩) (fun _ ↦ 0)
  else 0

/-- Definitional unfolding of `Matrix.hermitianLambdaMax`. -/
lemma hermitianLambdaMax_def (A : Matrix d d 𝕜) [Decidable A.IsHermitian] :
    A.hermitianLambdaMax = if h : 0 < Fintype.card d then
      if hA : A.IsHermitian then hA.eigenvalues₀ ⟨0, h⟩ else 0 else 0 := by
  unfold hermitianLambdaMax; split_ifs <;> rfl

/-- On nonempty `d`, `hermitianLambdaMax` of Hermitian `A` is `hA.eigenvalues₀ ⟨0, card_pos⟩`. -/
lemma IsHermitian.hermitianLambdaMax_eq_eigenvalues₀ [Nonempty d] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) : A.hermitianLambdaMax = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  classical simp only [hermitianLambdaMax_def, Fintype.card_pos, hA, ↓reduceDIte]

/-- On nonempty `d`, `hermitianLambdaMax` agrees with `IsHermitian.maxEigenvalue`. -/
lemma IsHermitian.hermitianLambdaMax_eq_maxEigenvalue [Nonempty d] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) : A.hermitianLambdaMax = hA.maxEigenvalue := by
  rw [hA.hermitianLambdaMax_eq_eigenvalues₀, hA.maxEigenvalue_def]

/-- For a non-Hermitian matrix, `hermitianLambdaMax` defaults to `0`. -/
lemma hermitianLambdaMax_of_not_isHermitian {A : Matrix d d 𝕜} (hA : ¬ A.IsHermitian) :
    A.hermitianLambdaMax = 0 := by
  classical simp only [hermitianLambdaMax_def, hA, ↓reduceDIte, dite_eq_ite, ite_self]

@[simp, grind =]
lemma hermitianLambdaMax_empty [IsEmpty d] (A : Matrix d d 𝕜) : A.hermitianLambdaMax = 0 := by
  classical simp [hermitianLambdaMax_def]

@[simp, grind =]
lemma hermitianLambdaMax_zero : (0 : Matrix d d 𝕜).hermitianLambdaMax = 0 := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd; have hZ : (0 : Matrix d d 𝕜).IsHermitian := isHermitian_zero
    rw [hZ.hermitianLambdaMax_eq_eigenvalues₀]
    simpa only [IsHermitian.eigenvalues_apply_equivOfCardEq, Pi.zero_apply] using
      congrFun (hZ.eigenvalues_eq_zero_iff.mpr rfl)
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)) ⟨0, Fintype.card_pos⟩)
  · have : IsEmpty d := not_nonempty_iff.mp hd; exact hermitianLambdaMax_empty _

/-- Over `ℝ`, `Matrix.hermitianLambdaMax` coincides identically with `Matrix.lambdaMax`. -/
theorem hermitianLambdaMax_real_eq_lambdaMax (A : Matrix d d ℝ) :
    A.hermitianLambdaMax = A.lambdaMax := by
  classical rw [hermitianLambdaMax_def, lambdaMax_def]

/-- Every eigenvalue of a Hermitian matrix `A` is bounded above by `A.hermitianLambdaMax`. -/
lemma IsHermitian.le_hermitianLambdaMax_eigenvalues {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (i : d) : hA.eigenvalues i ≤ A.hermitianLambdaMax := by
  have : Nonempty d := ⟨i⟩; rw [hA.hermitianLambdaMax_eq_eigenvalues₀]
  exact hA.eigenvalues₀_antitone (Fin.zero_le _)

/-- On a nonempty index type `d`, some eigenvalue of `A` attains `A.hermitianLambdaMax`. -/
lemma IsHermitian.exists_eigenvalues_eq_hermitianLambdaMax [Nonempty d] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) : ∃ i : d, hA.eigenvalues i = A.hermitianLambdaMax :=
  ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)) ⟨0, Fintype.card_pos⟩,
    by rw [hA.eigenvalues_apply_equivOfCardEq, hA.hermitianLambdaMax_eq_eigenvalues₀]⟩

private lemma IsHermitian.eigenvalues_le_of_le_smul_one_rclike {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : ℝ} (hs : s = 1 ∨ s = -1) {t : ℝ}
    (hle : s • A ≤ t • (1 : Matrix d d 𝕜)) (i : d) : s * hA.eigenvalues i ≤ t := by
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (hA.eigenvectorBasis i)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hA.eigenvectorBasis.norm_eq_one i,
    dotProduct_comm] at hi
  have h1 : RCLike.re (star (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp) = 1 := by
    simpa only [one_pow, RCLike.ofReal_one, RCLike.one_re] using congrArg RCLike.re hi
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (hA.eigenvectorBasis i).ofLp
  simp only [sub_mulVec, smul_mulVec, one_mulVec, hA.mulVec_eigenvectorBasis i, dotProduct_sub,
    dotProduct_smul, map_sub, RCLike.smul_re, h1, mul_one, sub_nonneg] at hq
  rcases hs with rfl | rfl <;> linarith

/-- On nonempty `d`, `A.hermitianLambdaMax ≤ t ↔ A ≤ t • 1` for Hermitian `A`. -/
theorem IsHermitian.hermitianLambdaMax_le_iff_le_smul_one [Nonempty d] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) (t : ℝ) : A.hermitianLambdaMax ≤ t ↔ A ≤ t • (1 : Matrix d d 𝕜) := by
  refine ⟨fun ht ↦ ?_, fun hle ↦ ?_⟩
  · rw [show A = cfc (fun x : ℝ ↦ x) A from (cfc_id' ℝ A hA.isSelfAdjoint).symm,
      show t • (1 : Matrix d d 𝕜) = cfc (fun _ : ℝ ↦ t) A by
        rw [cfc_const t A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    refine cfc_mono (fun x hx ↦ ?_) (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)
    rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
    exact (hA.le_hermitianLambdaMax_eigenvalues i).trans ht
  · obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_hermitianLambdaMax
    simpa only [one_mul, hi] using
      hA.eigenvalues_le_of_le_smul_one_rclike (s := 1) (Or.inl rfl) (by rwa [one_smul]) i

/-- Nonnegative real scalar multiplication scales `hermitianLambdaMax` linearly on Hermitian `A`. -/
theorem IsHermitian.hermitianLambdaMax_smul_of_nonneg {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) : (c • A).hermitianLambdaMax = c * A.hermitianLambdaMax := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rcases hc.eq_or_lt with rfl | hcpos
    · simp
    · have hcA := isHermitian_smul_real hA c
      refine le_antisymm ?_ ?_
      · rw [hcA.hermitianLambdaMax_le_iff_le_smul_one, Matrix.le_iff]
        simpa only [smul_sub, smul_smul] using
          (Matrix.le_iff.mp ((hA.hermitianLambdaMax_le_iff_le_smul_one _).mp le_rfl)).smul hcpos.le
      · rw [mul_comm, ← le_div_iff₀ hcpos, hA.hermitianLambdaMax_le_iff_le_smul_one, Matrix.le_iff]
        simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul, div_eq_inv_mul] using
          (Matrix.le_iff.mp ((hcA.hermitianLambdaMax_le_iff_le_smul_one _).mp le_rfl)).smul
            (inv_nonneg.mpr hcpos.le)
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp

/-- For a positive-semidefinite matrix, `hermitianLambdaMax` equals its Euclidean operator norm. -/
theorem PosSemidef.hermitianLambdaMax_eq_norm {A : Matrix d d 𝕜} (hA : A.PosSemidef) :
    A.hermitianLambdaMax = ‖A‖ := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rw [hA.isHermitian.hermitianLambdaMax_eq_eigenvalues₀, hA.l2_opNorm_eq_eigenvalues₀_zero]
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp [Subsingleton.elim A 0]

/-- The largest eigenvalue of a positive-semidefinite matrix is nonnegative. -/
lemma PosSemidef.hermitianLambdaMax_nonneg {A : Matrix d d 𝕜} (hA : A.PosSemidef) :
    0 ≤ A.hermitianLambdaMax := hA.hermitianLambdaMax_eq_norm.symm ▸ norm_nonneg A

@[simp, grind =]
lemma hermitianLambdaMax_one [Nonempty d] : (1 : Matrix d d 𝕜).hermitianLambdaMax = 1 := by
  rw [PosDef.one.posSemidef.hermitianLambdaMax_eq_norm, ← Matrix.diagonal_one,
    Matrix.l2_opNorm_diagonal]; simp

/-- For Hermitian `A`, `‖A‖ = max A.hermitianLambdaMax (-A).hermitianLambdaMax` (including empty
`d`). -/
theorem IsHermitian.l2_opNorm_eq_max_hermitianLambdaMax {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    ‖A‖ = max A.hermitianLambdaMax (-A).hermitianLambdaMax := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    have hle_norm {M : Matrix d d 𝕜} (hM : M.IsHermitian) : M.hermitianLambdaMax ≤ ‖M‖ := by
      obtain ⟨i, hi⟩ := hM.exists_eigenvalues_eq_hermitianLambdaMax
      rw [← hi, hM.l2_opNorm_eq_norm_eigenvalues]
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm hM.eigenvalues i)
    have hneg_eig (i : d) : -hA.eigenvalues i ≤ (-A).hermitianLambdaMax := by
      have hle : (-1 : ℝ) • A ≤ (-A).hermitianLambdaMax • (1 : Matrix d d 𝕜) := by
        simpa only [neg_smul, one_smul] using
          (hA.neg.hermitianLambdaMax_le_iff_le_smul_one _).mp le_rfl
      simpa only [neg_one_mul] using hA.eigenvalues_le_of_le_smul_one_rclike (Or.inr rfl) hle i
    have hnn : 0 ≤ max A.hermitianLambdaMax (-A).hermitianLambdaMax := by
      obtain ⟨i⟩ := hd
      linarith [hA.le_hermitianLambdaMax_eigenvalues i, hneg_eig i,
        le_max_left A.hermitianLambdaMax (-A).hermitianLambdaMax,
        le_max_right A.hermitianLambdaMax (-A).hermitianLambdaMax]
    refine le_antisymm (by
      rw [hA.l2_opNorm_eq_norm_eigenvalues]
      exact (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hneg_eig i, le_max_right A.hermitianLambdaMax (-A).hermitianLambdaMax],
          (hA.le_hermitianLambdaMax_eigenvalues i).trans (le_max_left _ _)⟩)
      (max_le (hle_norm hA) (by simpa only [norm_neg] using hle_norm hA.neg))
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp [Subsingleton.elim A 0]

/-- The largest eigenvalue of a Hermitian matrix is bounded above by its Euclidean operator norm. -/
lemma IsHermitian.hermitianLambdaMax_le_norm {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    A.hermitianLambdaMax ≤ ‖A‖ := hA.l2_opNorm_eq_max_hermitianLambdaMax.symm ▸ le_max_left _ _

/-- For Hermitian `A`, `‖A‖ ≤ t ↔ A.hermitianLambdaMax ≤ t ∧ (-A).hermitianLambdaMax ≤ t`. -/
theorem IsHermitian.norm_le_iff_hermitianLambdaMax_le {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (t : ℝ) : ‖A‖ ≤ t ↔ A.hermitianLambdaMax ≤ t ∧ (-A).hermitianLambdaMax ≤ t := by
  rw [hA.l2_opNorm_eq_max_hermitianLambdaMax, max_le_iff]

/-- **Weyl subadditivity**: `(A + B).hermitianLambdaMax ≤ A.hermitianLambdaMax +
B.hermitianLambdaMax` for Hermitian `A, B`. -/
theorem IsHermitian.hermitianLambdaMax_add_le {A B : Matrix d d 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (A + B).hermitianLambdaMax ≤ A.hermitianLambdaMax + B.hermitianLambdaMax := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rw [(hA.add hB).hermitianLambdaMax_eq_eigenvalues₀, hA.hermitianLambdaMax_eq_eigenvalues₀,
      hB.hermitianLambdaMax_eq_eigenvalues₀]
    exact hA.eigenvalues₀_add_le hB (by simp)
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp

/-- **Weyl perturbation bound**: `|A.hermitianLambdaMax - B.hermitianLambdaMax| ≤ ‖A - B‖` for
Hermitian `A, B`. -/
theorem IsHermitian.abs_hermitianLambdaMax_sub_le_norm {A B : Matrix d d 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : |A.hermitianLambdaMax - B.hermitianLambdaMax| ≤ ‖A - B‖ := by
  by_cases hd : Nonempty d
  · have : Nonempty d := hd
    rw [hA.hermitianLambdaMax_eq_eigenvalues₀, hB.hermitianLambdaMax_eq_eigenvalues₀]
    exact hA.abs_eigenvalues₀_sub_le_norm hB ⟨0, Fintype.card_pos⟩
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp [Subsingleton.elim (A - B) 0]

/-- `hermitianLambdaMax` is continuous on `{A : Matrix d d 𝕜 | A.IsHermitian}`. -/
theorem continuousOn_hermitianLambdaMax :
    ContinuousOn (hermitianLambdaMax : Matrix d d 𝕜 → ℝ) {A | A.IsHermitian} := by
  rw [Metric.continuousOn_iff]; intro A hA ε hε
  exact ⟨ε, hε, fun B hB hdist ↦ Real.dist_eq B.hermitianLambdaMax A.hermitianLambdaMax ▸
    (hB.abs_hermitianLambdaMax_sub_le_norm hA).trans_lt (dist_eq_norm B A ▸ hdist)⟩

/-- `{A : Matrix d d 𝕜 | A.IsHermitian ∧ s ≤ A.hermitianLambdaMax}` is closed in `Matrix d d 𝕜`. -/
theorem isClosed_isHermitian_and_le_hermitianLambdaMax (s : ℝ) :
    IsClosed {A : Matrix d d 𝕜 | A.IsHermitian ∧ s ≤ A.hermitianLambdaMax} := by
  have hH : IsClosed {A : Matrix d d 𝕜 | A.IsHermitian} :=
    isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  exact (show {A : Matrix d d 𝕜 | A.IsHermitian ∧ s ≤ A.hermitianLambdaMax} =
      {A | A.IsHermitian} ∩ hermitianLambdaMax ⁻¹' Ici s by ext; rfl) ▸
    continuousOn_hermitianLambdaMax.preimage_isClosed_of_isClosed hH isClosed_Ici

/-- `{A : Matrix d d 𝕜 | A.IsHermitian ∧ s ≤ A.hermitianLambdaMax}` is Borel measurable. -/
theorem measurableSet_isHermitian_and_le_hermitianLambdaMax (s : ℝ) :
    MeasurableSet {A : Matrix d d 𝕜 | A.IsHermitian ∧ s ≤ A.hermitianLambdaMax} :=
  (isClosed_isHermitian_and_le_hermitianLambdaMax s).measurableSet

end HermitianLambdaMax

/-! ### 2. One-Sided Scalar and Matrix Bernstein MGF Bounds -/

section OneSidedMGF

private lemma two_mul_three_pow_le_factorial (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ, pow_succ]
    exact (by ring : 2 * (3 ^ k * 3) = 3 * (2 * 3 ^ k)).trans_le (Nat.mul_le_mul (by omega) ih)

private lemma exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun v ↦ 1 - v + v ^ 2 / 2 - Real.exp (-v)
  have hf_deriv (v : ℝ) : HasDerivAt f (-1 + v + Real.exp (-v)) v :=
    (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).add
      (((hasDerivAt_id' v).pow 2).div_const 2) |>.sub
      (hasDerivAt_id' v).neg.exp).congr_deriv (by dsimp; ring)
  have h0u := monotone_of_deriv_nonneg (fun v ↦ (hf_deriv v).differentiableAt)
    (fun v ↦ by rw [(hf_deriv v).deriv]; linarith [Real.add_one_le_exp (-v)]) hu
  dsimp only [f] at h0u; norm_num at h0u; linarith

/-- **One-sided scalar Bernstein exponential inequality**: for `x ≤ T`, `0 ≤ T`, `0 ≤ θ`, and
`θ * T < 3`, `Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * T / 3))) * x ^ 2`. -/
theorem real_exp_le_one_add_add_sq_of_le {x T θ : ℝ} (hx : x ≤ T) (hT : 0 ≤ T)
    (hθ : 0 ≤ θ) (hθT : θ * T < 3) :
    Real.exp (θ * x) ≤ 1 + θ * x + (θ ^ 2 / (2 * (1 - θ * T / 3))) * x ^ 2 := by
  rcases le_or_gt 0 x with hx0 | hxneg
  · set t : ℝ := θ * x
    have htabs : |t| ≤ θ * T :=
      (abs_of_nonneg (mul_nonneg hθ hx0)).trans_le (mul_le_mul_of_nonneg_left hx hθ)
    have hshift := (hasSum_nat_add_iff' 2).mpr
      (show HasSum (fun k : ℕ ↦ t ^ k / (k.factorial : ℝ)) (Real.exp t) by
        simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t)
    rw [show ∑ i ∈ Finset.range 2, t ^ i / (i.factorial : ℝ) = 1 + t by
      simp [Finset.sum_range_succ]] at hshift
    have hle := hasSum_le (fun k : ℕ ↦ by
      have hfac : (2 * 3 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast two_mul_three_pow_le_factorial k
      have hnum : t ^ (k + 2) ≤ t ^ 2 * (θ * T) ^ k := (le_abs_self _).trans (by
        rw [abs_pow, pow_add, mul_comm, sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htabs k) (sq_nonneg t))
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        ((div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans_eq
          (by rw [div_pow]; ring))) hshift
      ((hasSum_geometric_of_lt_one (by positivity) (by linarith : θ * T / 3 < 1)).mul_left
        (t ^ 2 / 2))
    have hne : 1 - θ * T / 3 ≠ 0 := by linarith
    have hsimp : (t ^ 2 / 2) * (1 - θ * T / 3)⁻¹ = (θ ^ 2 / (2 * (1 - θ * T / 3))) * x ^ 2 := by
      simp only [t]; field_simp [hne]
    linarith
  · set u : ℝ := -θ * x
    have h1 := exp_neg_le_one_sub_add_sq_div_two (show 0 ≤ u by dsimp only [u]; nlinarith)
    have h3 := mul_le_mul_of_nonneg_right (show θ ^ 2 / 2 ≤ θ ^ 2 / (2 * (1 - θ * T / 3)) from
      div_le_div_of_nonneg_left (sq_nonneg θ) (by linarith) (by nlinarith)) (sq_nonneg x)
    have heq1 : -u = θ * x := by dsimp only [u]; ring
    have heq2 : u ^ 2 / 2 = (θ ^ 2 / 2) * x ^ 2 := by dsimp only [u]; ring
    rw [heq1] at h1; linarith

variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

private lemma cfc_real_exp_eq_exp_rclike {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    cfc Real.exp A = exp A := CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma continuous_exp_rclike : Continuous (exp : Matrix d d 𝕜 → Matrix d d 𝕜) := by
  let +nondep : NormedAlgebra ℚ (Matrix d d 𝕜) := .restrictScalars ℚ ℝ (Matrix d d 𝕜)
  exact NormedSpace.exp_continuous

private lemma norm_exp_le_of_isHermitian_rclike {A : Matrix d d 𝕜} (hA : A.IsHermitian) {r : ℝ}
    (hAr : ‖A‖ ≤ r) : ‖exp A‖ ≤ Real.exp r := by
  rw [← cfc_real_exp_eq_exp_rclike hA]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg x)]
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((show |hA.eigenvalues i| ≤ ‖A‖ by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i).trans hAr))

/-- **One-sided operator Bernstein MGF inequality**: for Hermitian `X : Matrix d d 𝕜` with
`X.hermitianLambdaMax ≤ T`, `0 ≤ T`, `0 ≤ θ`, and `θ * T < 3`,
`exp (θ • X) ≤ 1 + θ • X + (θ ^ 2 / (2 * (1 - θ * T / 3))) • X ^ 2`. -/
theorem exp_smul_le_one_add_add_sq_of_hermitianLambdaMax_le {X : Matrix d d 𝕜}
    (hX : X.IsHermitian) {T θ : ℝ} (hXT : X.hermitianLambdaMax ≤ T) (hT : 0 ≤ T)
    (hθ : 0 ≤ θ) (hθT : θ * T < 3) :
    exp (θ • X) ≤ 1 + θ • X + (θ ^ 2 / (2 * (1 - θ * T / 3))) • X ^ 2 := by
  set c : ℝ := θ ^ 2 / (2 * (1 - θ * T / 3)); have hfin := X.finite_real_spectrum
  rw [← cfc_real_exp_eq_exp_rclike (isHermitian_smul_real hX θ),
    ← cfc_comp_smul θ Real.exp X Real.continuous_exp.continuousOn hX.isSelfAdjoint,
    show (1 : Matrix d d 𝕜) + θ • X + c • X ^ 2 = cfc (fun x : ℝ ↦ 1 + θ * x + c * x ^ 2) X by
      rw [cfc_add X (fun x : ℝ ↦ 1 + θ * x) (fun x : ℝ ↦ c * x ^ 2)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_add X (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ θ * x)
          (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_const (1 : ℝ) X, map_one, cfc_const_mul θ _ X (hfin.continuousOn _),
        cfc_id' ℝ X hX.isSelfAdjoint, cfc_const_mul c _ X (hfin.continuousOn _),
        cfc_pow_id X 2 hX.isSelfAdjoint]]
  refine cfc_mono (fun x hx ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [hX.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
  exact real_exp_le_one_add_add_sq_of_le
    ((hX.le_hermitianLambdaMax_eigenvalues i).trans hXT) hT hθ hθT

private def truncClosedBall (R : ℝ) : Matrix d d 𝕜 → Matrix d d 𝕜 :=
  (Metric.closedBall (0 : Matrix d d 𝕜) R).indicator id

private lemma measurable_truncClosedBall (R : ℝ) :
    Measurable (truncClosedBall R : Matrix d d 𝕜 → Matrix d d 𝕜) :=
  measurable_id.indicator Metric.isClosed_closedBall.measurableSet

private lemma truncClosedBall_of_norm_le {R : ℝ} {M : Matrix d d 𝕜} (hM : ‖M‖ ≤ R) :
    truncClosedBall R M = M :=
  indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hM) id

private lemma truncClosedBall_of_lt_norm {R : ℝ} {M : Matrix d d 𝕜} (hM : R < ‖M‖) :
    truncClosedBall R M = 0 :=
  indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hM) id

private lemma norm_truncClosedBall_le_self (R : ℝ) (M : Matrix d d 𝕜) :
    ‖truncClosedBall R M‖ ≤ ‖M‖ := by
  rcases le_or_gt ‖M‖ R with h | h
  · rw [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, norm_zero]; exact norm_nonneg M

private lemma norm_truncClosedBall_le {R : ℝ} (hR : 0 ≤ R) (M : Matrix d d 𝕜) :
    ‖truncClosedBall R M‖ ≤ R := by
  rcases le_or_gt ‖M‖ R with h | h
  · rwa [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, norm_zero]; exact hR

private lemma isHermitian_truncClosedBall (R : ℝ) {M : Matrix d d 𝕜} (hM : M.IsHermitian) :
    (truncClosedBall R M).IsHermitian := by
  rcases le_or_gt ‖M‖ R with h | h
  · rwa [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h]; exact isHermitian_zero

private lemma hermitianLambdaMax_truncClosedBall_le (R : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {M : Matrix d d 𝕜} (hM : M.hermitianLambdaMax ≤ T) :
    (truncClosedBall R M).hermitianLambdaMax ≤ T := by
  rcases le_or_gt ‖M‖ R with h | h
  · rwa [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, hermitianLambdaMax_zero]; exact hT

private lemma truncClosedBall_sq_le_sq (R : ℝ) {M : Matrix d d 𝕜} (hM : M.IsHermitian) :
    (truncClosedBall R M) ^ 2 ≤ M ^ 2 := by
  rcases le_or_gt ‖M‖ R with h | h
  · rw [truncClosedBall_of_norm_le h]
  · rw [truncClosedBall_of_lt_norm h, zero_pow (by decide : 2 ≠ 0)]
    exact Matrix.nonneg_iff_posSemidef.mpr (posSemidef_sq_of_isHermitian hM)

private lemma isHermitian_integral_rclike {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix d d 𝕜} (hf_int : Integrable f μ) (hf_h : ∀ᵐ ω ∂μ, (f ω).IsHermitian) :
    (∫ ω, f ω ∂μ).IsHermitian := by
  let T : Matrix d d 𝕜 →L[ℝ] Matrix d d 𝕜 :=
    { toFun := conjTranspose, map_add' := conjTranspose_add
      map_smul' := fun _ _ ↦ by simp [conjTranspose_smul]
      cont := continuous_id.matrix_conjTranspose }
  change T (∫ ω, f ω ∂μ) = ∫ ω, f ω ∂μ
  exact (T.integral_comp_comm hf_int).symm.trans (integral_congr_ae hf_h)

private lemma integral_mono_loewner_ae_rclike {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix d d 𝕜} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := hfg.mono fun _ ↦ Matrix.le_iff.mp
  have hH := isHermitian_integral_rclike (hg.sub hf) (hpsd.mono fun _ h ↦ h.isHermitian)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  let L : Matrix d d 𝕜 →L[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (star v ⬝ᵥ M *ᵥ v)
      map_add' := fun _ _ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul, RCLike.smul_re]
      cont := by fun_prop }
  change 0 ≤ L (∫ ω, (g - f) ω ∂μ); rw [(L.integral_comp_comm (hg.sub hf)).symm]
  exact integral_nonneg_of_ae (hpsd.mono fun _ h ↦ h.re_dotProduct_nonneg v)

private lemma re_trace_exp_nonneg_of_isHermitian {A : Matrix d d 𝕜} (hA : A.IsHermitian) :
    0 ≤ RCLike.re (exp A).trace := by
  rw [hA.posDef_exp.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa only [RCLike.ofReal_re] using hA.posDef_exp.posSemidef.eigenvalues_nonneg i

private lemma re_trace_exp_smul_eq_sum_eigenvalues {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (θ : ℝ) : RCLike.re (exp (θ • A)).trace = ∑ i : d, Real.exp (θ * hA.eigenvalues i) := by
  rw [← cfc_real_exp_eq_exp_rclike (isHermitian_smul_real hA θ),
    ← cfc_comp_smul θ Real.exp A Real.continuous_exp.continuousOn hA.isSelfAdjoint,
    hA.trace_cfc, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _

section OneSidedSumMGF
variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma posDef_integral_exp_rclike {Z : Ω → Matrix d d 𝕜} (hZm : AEMeasurable Z μ)
    (hZh : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) {b : ℝ} (hZb : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ b) :
    (∫ ω, exp (Z ω) ∂μ).PosDef := by
  have hint : Integrable (fun ω ↦ exp (Z ω)) μ := Integrable.of_bound
    (continuous_exp_rclike.measurable.comp_aemeasurable hZm).aestronglyMeasurable
    (Real.exp b) (hZh.and hZb |>.mono fun _ ⟨hh, hb⟩ ↦ norm_exp_le_of_isHermitian_rclike hh hb)
  have hle : Real.exp (-b) • (1 : Matrix d d 𝕜) ≤ ∫ ω, exp (Z ω) ∂μ := by
    rw [← show ∫ _ : Ω, Real.exp (-b) • (1 : Matrix d d 𝕜) ∂μ =
        Real.exp (-b) • (1 : Matrix d d 𝕜) by rw [integral_const, probReal_univ, one_smul]]
    refine integral_mono_loewner_ae_rclike (integrable_const _) hint ?_
    filter_upwards [hZh, hZb] with ω hh hb
    rw [← cfc_real_exp_eq_exp_rclike hh,
      show Real.exp (-b) • (1 : Matrix d d 𝕜) = cfc (fun _ : ℝ ↦ Real.exp (-b)) (Z ω) by
        rw [cfc_const (Real.exp (-b)) (Z ω), Algebra.algebraMap_eq_smul_one]]
    refine cfc_mono (fun x hx ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le ?_))
      ((Z ω).finite_real_spectrum.continuousOn _) ((Z ω).finite_real_spectrum.continuousOn _)
    rw [hh.spectrum_real_eq_range_eigenvalues] at hx; obtain ⟨i, rfl⟩ := hx
    exact (show |hh.eigenvalues i| ≤ ‖Z ω‖ by
      rw [hh.l2_opNorm_eq_norm_eigenvalues]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm hh.eigenvalues i).trans hb
  simpa only [add_sub_cancel] using (PosDef.one.smul (Real.exp_pos (-b))).add_posSemidef
    (Matrix.le_iff.mp hle)

private lemma lintegral_ofReal_re_trace_exp_sum_le
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T θ : ℝ} (hT : 0 ≤ T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    (hθ : 0 ≤ θ) (hθT : θ * T < 3) :
    ∫⁻ ω, ENNReal.ofReal (RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace) ∂μ ≤
      ENNReal.ofReal (RCLike.re (exp ((θ ^ 2 / (2 * (1 - θ * T / 3))) •
        ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ)).trace) := by
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * T / 3))
  have hg_nn : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
  set V : Matrix d d 𝕜 := ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ
  let W (N : ℕ) (i : ι) (ω : Ω) : Matrix d d 𝕜 := truncClosedBall (N : ℝ) (Z i ω)
  let φN (N : ℕ) (ω : Ω) : ℝ := RCLike.re (exp (θ • ∑ i ∈ s_idx, W N i ω)).trace
  let φ (ω : Ω) : ℝ := RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace
  let m (N : ℕ) (i : ι) : Matrix d d 𝕜 := ∫ ω, W N i ω ∂μ
  let B (N : ℕ) : ℝ := RCLike.re (exp (θ • (∑ i ∈ s_idx, m N i) + g • V)).trace
  have hWN_meas (N : ℕ) (i : ι) : AEMeasurable (W N i) μ :=
    (measurable_truncClosedBall (N : ℝ)).comp_aemeasurable (hZ_meas i)
  have hφN_meas (N : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (φN N ω)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_re_trace_rclike.comp (continuous_exp_rclike.comp
        (continuous_const_smul θ))).measurable.comp_aemeasurable
        (aemeasurable_finsetSum_rclike (hWN_meas N) s_idx))
  have hstep (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (φN N ω) ∂μ ≤ ENNReal.ofReal (B N) := by
    let U : ι → Ω → Matrix d d 𝕜 := fun i ω ↦ θ • W N i ω
    have hW_ind : iIndepFun (W N) μ := hZ_ind.comp (fun _ ↦ truncClosedBall (N : ℝ))
      (fun _ ↦ measurable_truncClosedBall (N : ℝ))
    have hU_ind : iIndepFun U μ := hW_ind.comp (fun _ M ↦ θ • M) (fun _ ↦ measurable_const_smul θ)
    have hU_m (i : ι) : AEMeasurable (U i) μ := (hWN_meas N i).const_smul θ
    have hW_h (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, (W N i ω).IsHermitian :=
      (hZ_herm i hi).mono fun _ hω ↦ isHermitian_truncClosedBall (N : ℝ) hω
    have hU_h (i : ι) (hi : i ∈ s_idx) : ∀ᵐ ω ∂μ, (U i ω).IsHermitian :=
      (hW_h i hi).mono fun _ hω ↦ isHermitian_smul_real hω θ
    have hU_b (i : ι) (_ : i ∈ s_idx) : ∀ᵐ ω ∂μ, ‖U i ω‖ ≤ θ * (N : ℝ) :=
      Eventually.of_forall fun ω ↦ by
        simpa only [U, norm_smul, Real.norm_of_nonneg hθ] using
          mul_le_mul_of_nonneg_left (norm_truncClosedBall_le (Nat.cast_nonneg N) _) hθ
    have hmaster := integral_re_trace_exp_add_sum_le hU_ind hU_m hU_h hU_b isHermitian_zero
    simp only [zero_add] at hmaster
    have hterm (i : ι) (hi : i ∈ s_idx) :
        cfc Real.log (∫ ω, exp (U i ω) ∂μ) ≤ θ • m N i + g • ∫ ω, (Z i ω) ^ 2 ∂μ := by
      have hUi_int : Integrable (fun ω ↦ exp (U i ω)) μ := Integrable.of_bound
        (continuous_exp_rclike.measurable.comp_aemeasurable (hU_m i)).aestronglyMeasurable
        (Real.exp (θ * (N : ℝ))) ((hU_h i hi).and (hU_b i hi) |>.mono fun _ ⟨hh, hb⟩ ↦
          norm_exp_le_of_isHermitian_rclike hh hb)
      have hWi_int : Integrable (W N i) μ := Integrable.of_bound
        (hWN_meas N i).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun ω ↦ norm_truncClosedBall_le (Nat.cast_nonneg N) _)
      have hθWi_int : Integrable (fun ω ↦ θ • W N i ω) μ := hWi_int.smul θ
      have h12 : Integrable (fun ω ↦ (1 : Matrix d d 𝕜) + θ • W N i ω) μ :=
        (integrable_const _).add hθWi_int
      have h3 : Integrable (fun ω ↦ g • (Z i ω) ^ 2) μ := (hZ_sq_int i hi).smul g
      have hae_le : ∀ᵐ ω ∂μ, exp (U i ω) ≤
          ((fun ω ↦ (1 : Matrix d d 𝕜) + θ • W N i ω) + fun ω ↦ g • (Z i ω) ^ 2) ω := by
        filter_upwards [hZ_herm i hi, hZ_ub i hi] with ω hzh hzub
        exact (exp_smul_le_one_add_add_sq_of_hermitianLambdaMax_le
          (isHermitian_truncClosedBall (N : ℝ) hzh)
          (hermitianLambdaMax_truncClosedBall_le (N : ℝ) hT hzub) hT hθ hθT).trans
          (add_le_add_right (Matrix.le_iff.mpr (smul_sub g ((Z i ω) ^ 2) ((W N i ω) ^ 2) ▸
            (Matrix.le_iff.mp (truncClosedBall_sq_le_sq (N : ℝ) hzh)).smul hg_nn)) _)
      have hint_le : ∫ ω, exp (U i ω) ∂μ ≤ 1 + (θ • m N i + g • ∫ ω, (Z i ω) ^ 2 ∂μ) :=
        (integral_mono_loewner_ae_rclike hUi_int (h12.add h3) hae_le).trans_eq
          (by rw [integral_add' h12 h3,
            integral_add (integrable_const (1 : Matrix d d 𝕜)) hθWi_int,
            integral_const, probReal_univ, one_smul, integral_smul, integral_smul, add_assoc])
      have hM_herm : (θ • m N i + g • ∫ ω, (Z i ω) ^ 2 ∂μ).IsHermitian :=
        (isHermitian_smul_real (isHermitian_integral_rclike hWi_int (hW_h i hi)) θ).add
          (isHermitian_smul_real (isHermitian_integral_rclike (hZ_sq_int i hi)
            ((hZ_herm i hi).mono fun _ hω ↦ (posSemidef_sq_of_isHermitian hω).isHermitian)) g)
      exact (cfc_log_le_cfc_log_of_le (posDef_integral_exp_rclike (hU_m i) (hU_h i hi) (hU_b i hi))
        (hint_le.trans (one_add_le_exp_of_isHermitian hM_herm))).trans_eq hM_herm.cfc_log_exp
    have hsum_le : ∑ i ∈ s_idx, cfc Real.log (∫ ω, exp (U i ω) ∂μ) ≤
        θ • (∑ i ∈ s_idx, m N i) + g • V :=
      (Finset.sum_le_sum hterm).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum])
    have hsum_h : (∑ i ∈ s_idx, cfc Real.log (∫ ω, exp (U i ω) ∂μ)).IsHermitian :=
      isHermitian_finsetSum_rclike fun _ _ ↦ isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
    have hφN_int : Integrable (φN N) μ := by
      have hc : Continuous fun M : Matrix d d 𝕜 ↦ RCLike.re (exp (θ • M)).trace :=
        continuous_re_trace_rclike.comp (continuous_exp_rclike.comp (continuous_const_smul θ))
      refine Integrable.of_bound (hc.measurable.comp_aemeasurable
        (aemeasurable_finsetSum_rclike (hWN_meas N) s_idx)).aestronglyMeasurable
        ((Fintype.card d : ℝ) * Real.exp (θ * ((s_idx.card : ℝ) * (N : ℝ)))) ?_
      filter_upwards [(ae_ball_iff s_idx.countable_toSet).mpr hW_h] with ω hω
      have hsh := isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ
      have hsn : ‖θ • ∑ i ∈ s_idx, W N i ω‖ ≤ θ * ((s_idx.card : ℝ) * (N : ℝ)) := by
        rw [norm_smul, Real.norm_of_nonneg hθ]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le s_idx _).trans
          ((Finset.sum_le_sum fun i _ ↦ norm_truncClosedBall_le (Nat.cast_nonneg N) _).trans
            (by simp))) hθ
      rw [Real.norm_eq_abs]
      exact (RCLike.abs_re_le_norm _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_exp_le_of_isHermitian_rclike hsh hsn)
          (Nat.cast_nonneg _)))
    have hφN_nn : 0 ≤ᵐ[μ] φN N :=
      ((ae_ball_iff s_idx.countable_toSet).mpr hW_h).mono fun _ hω ↦
        re_trace_exp_nonneg_of_isHermitian
          (isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ)
    rw [← ofReal_integral_eq_lintegral_ofReal hφN_int hφN_nn]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [φN, U, smul_sum, B] using hmaster.trans (re_trace_exp_le_of_le hsum_h hsum_le))
  have hm_tendsto (i : ι) (hi : i ∈ s_idx) : Tendsto (fun N : ℕ ↦ m N i) atTop (𝓝 0) := by
    rw [← hZ_mean i hi]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z i ω‖)
      (fun N ↦ (hWN_meas N i).aestronglyMeasurable) (hZ_int i hi).norm
      (fun N ↦ Eventually.of_forall fun ω ↦ norm_truncClosedBall_le_self (N : ℝ) (Z i ω))
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop ⌈‖Z i ω‖⌉₊] with N hN
    exact (truncClosedBall_of_norm_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN))).symm
  have hB_tendsto : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (B N)) atTop
      (𝓝 (ENNReal.ofReal (RCLike.re (exp (g • V)).trace))) := by
    have hsum_m : Tendsto (fun N : ℕ ↦ ∑ i ∈ s_idx, m N i) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum s_idx hm_tendsto
    have harg : Tendsto (fun N : ℕ ↦ θ • (∑ i ∈ s_idx, m N i) + g • V) atTop (𝓝 (g • V)) := by
      simpa only [smul_zero, zero_add] using (hsum_m.const_smul θ).add_const (g • V)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((continuous_re_trace_rclike.comp continuous_exp_rclike).continuousAt.tendsto.comp harg)
  have hpt (ω : Ω) : liminf (fun N : ℕ ↦ ENNReal.ofReal (φN N ω)) atTop =
      ENNReal.ofReal (φ ω) := by
    refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (s_idx.sup fun i ↦ ⌈‖Z i ω‖⌉₊)] with N hN
    have hN_eq : ∀ i ∈ s_idx, W N i ω = Z i ω := fun i hi ↦
      truncClosedBall_of_norm_le ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((Finset.le_sup (f := fun i ↦ ⌈‖Z i ω‖⌉₊) hi).trans hN)))
    simp only [φ, φN, Finset.sum_congr rfl hN_eq]
  calc ∫⁻ ω, ENNReal.ofReal (φ ω) ∂μ
      = ∫⁻ ω, liminf (fun N : ℕ ↦ ENNReal.ofReal (φN N ω)) atTop ∂μ := by simp_rw [hpt]
    _ ≤ liminf (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (φN N ω) ∂μ) atTop := lintegral_liminf_le' hφN_meas
    _ ≤ liminf (fun N : ℕ ↦ ENNReal.ofReal (B N)) atTop :=
          liminf_le_liminf (Eventually.of_forall hstep)
    _ = ENNReal.ofReal (RCLike.re (exp (g • V)).trace) := hB_tendsto.liminf_eq

/-- **Exponential trace MGF integrability under one-sided `hermitianLambdaMax` bounds**: for
independent centered `L²` Hermitian `Z i` with `(Z i ω).hermitianLambdaMax ≤ T` a.e. (`0 ≤ T`,
`0 ≤ θ`, `θ * T < 3`), `ω ↦ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace` is `μ`-integrable. -/
theorem integrable_re_trace_exp_sum_of_hermitianLambdaMax_le
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T θ : ℝ} (hT : 0 ≤ T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    (hθ : 0 ≤ θ) (hθT : θ * T < 3) :
    Integrable (fun ω ↦ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace) μ := by
  have hc : Continuous fun M : Matrix d d 𝕜 ↦ RCLike.re (exp (θ • M)).trace :=
    continuous_re_trace_rclike.comp (continuous_exp_rclike.comp (continuous_const_smul θ))
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace :=
    ((ae_ball_iff s_idx.countable_toSet).mpr hZ_herm).mono fun _ hω ↦
      re_trace_exp_nonneg_of_isHermitian (isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ)
  refine ⟨(hc.measurable.comp_aemeasurable
    (aemeasurable_finsetSum_rclike hZ_meas s_idx)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr_ae (hnn.mono fun _ hω ↦ Real.eNorm_eq_ofReal hω)]
  exact (lintegral_ofReal_re_trace_exp_sum_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int hZ_mean
    hT hZ_ub hθ hθT).trans_lt ENNReal.ofReal_lt_top

/-- **One-sided Matrix Bernstein MGF bound (matrix-variance trace-exponential form)**:
`∫ re (exp (θ • ∑ Z i)).trace ≤ re (exp ((θ ^ 2 / (2 * (1 - θ * T / 3))) • ∑ ∫ (Z i)^2)).trace`. -/
theorem integral_re_trace_exp_sum_le_re_trace_exp_of_hermitianLambdaMax_le
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T θ : ℝ} (hT : 0 ≤ T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    (hθ : 0 ≤ θ) (hθT : θ * T < 3) :
    ∫ ω, RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace ∂μ ≤
      RCLike.re (exp ((θ ^ 2 / (2 * (1 - θ * T / 3))) •
        ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ)).trace := by
  have hint := integrable_re_trace_exp_sum_of_hermitianLambdaMax_le hZ_ind hZ_meas hZ_herm hZ_int
    hZ_sq_int hZ_mean hT hZ_ub hθ hθT
  have hnn : ∀ᵐ ω ∂μ, 0 ≤ RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace :=
    ((ae_ball_iff s_idx.countable_toSet).mpr hZ_herm).mono fun _ hω ↦
      re_trace_exp_nonneg_of_isHermitian (isHermitian_smul_real (isHermitian_finsetSum_rclike hω) θ)
  have hV_h : ((θ ^ 2 / (2 * (1 - θ * T / 3))) • ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).IsHermitian :=
    isHermitian_smul_real (isHermitian_finsetSum_rclike fun i hi ↦
      isHermitian_integral_rclike (hZ_sq_int i hi)
        ((hZ_herm i hi).mono fun _ hω ↦ (posSemidef_sq_of_isHermitian hω).isHermitian)) _
  have hle := lintegral_ofReal_re_trace_exp_sum_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int hZ_mean
    hT hZ_ub hθ hθT
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (re_trace_exp_nonneg_of_isHermitian hV_h)).mp hle

/-- **One-sided Matrix Bernstein MGF bound (ambient-dimension norm form)**: for independent centered
`L²` Hermitian `Z i` with `(Z i ω).hermitianLambdaMax ≤ T` a.e. (`0 ≤ T`, `0 ≤ θ`, `θ * T < 3`),
`∫ re (exp (θ • ∑ Z i)).trace ≤ card d * exp ((θ ^ 2 / (2 * (1 - θ * T / 3))) * ‖∑ ∫ (Z i)^2‖)`. -/
theorem integral_re_trace_exp_sum_le_of_hermitianLambdaMax_le
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T θ : ℝ} (hT : 0 ≤ T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    (hθ : 0 ≤ θ) (hθT : θ * T < 3) :
    ∫ ω, RCLike.re (exp (θ • ∑ i ∈ s_idx, Z i ω)).trace ∂μ ≤
      (Fintype.card d : ℝ) *
        Real.exp ((θ ^ 2 / (2 * (1 - θ * T / 3))) * ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖) := by
  set g : ℝ := θ ^ 2 / (2 * (1 - θ * T / 3))
  have hg_nn : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
  have hV_h : (g • ∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ).IsHermitian :=
    isHermitian_smul_real (isHermitian_finsetSum_rclike fun i hi ↦
      isHermitian_integral_rclike (hZ_sq_int i hi)
        ((hZ_herm i hi).mono fun _ hω ↦ (posSemidef_sq_of_isHermitian hω).isHermitian)) g
  exact (integral_re_trace_exp_sum_le_re_trace_exp_of_hermitianLambdaMax_le hZ_ind hZ_meas
    hZ_herm hZ_int hZ_sq_int hZ_mean hT hZ_ub hθ hθT).trans ((le_abs_self _).trans
    ((RCLike.abs_re_le_norm _).trans ((norm_trace_le_card_mul_l2_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_exp_le_of_isHermitian_rclike hV_h
        (by rw [norm_smul, Real.norm_of_nonneg hg_nn])) (Nat.cast_nonneg _)))))

end OneSidedSumMGF
end OneSidedMGF

/-! ### 3. Tropp's Ambient-Dimension One-Sided Matrix Bernstein Inequalities -/

section TailInequalities
variable {𝕜 d ι Ω : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma exp_le_re_trace_exp_of_hermitianLambdaMax_ge [Nonempty d] {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {θ s : ℝ} (hθ : 0 ≤ θ) (hs : s ≤ A.hermitianLambdaMax) :
    Real.exp (θ * s) ≤ RCLike.re (exp (θ • A)).trace := by
  obtain ⟨i₀, hi₀⟩ := hA.exists_eigenvalues_eq_hermitianLambdaMax
  rw [re_trace_exp_smul_eq_sum_eigenvalues hA θ]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hi₀ ▸ hs) hθ)).trans
    (Finset.single_le_sum (f := fun i ↦ Real.exp (θ * hA.eigenvalues i))
      (fun i _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀))

/-- **Tropp's ambient-dimension one-sided Matrix Bernstein inequality (`Measure.real` form)**: for
independent centered `L²` Hermitian `Z i` (`i ∈ s_idx`) on nonempty `d` satisfying
`(Z i ω).hermitianLambdaMax ≤ T` a.e. (`0 < T`), `‖∑ i ∈ s_idx, ∫ (Z i) ^ 2‖ ≤ σ_sq`, and `0 < s`,
`μ.real {ω | s ≤ (∑ Z i ω).hermitianLambdaMax} ≤ card d * exp (-(s^2 / 2) / (σ_sq + T * s / 3))`. -/
theorem probReal_hermitianLambdaMax_sum_ge_le [Nonempty d]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T : ℝ} (hT : 0 < T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    {σ_sq : ℝ} (hσ : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ σ_sq) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (σ_sq + T * s / 3)) := by
  have hσ_nn : 0 ≤ σ_sq := (norm_nonneg _).trans hσ
  set Y : Ω → Matrix d d 𝕜 := fun ω ↦ ∑ i ∈ s_idx, Z i ω
  have hY_herm : ∀ᵐ ω ∂μ, (Y ω).IsHermitian :=
    ((ae_ball_iff s_idx.countable_toSet).mpr hZ_herm).mono fun _ ↦ isHermitian_finsetSum_rclike
  have h_eps : ∀ ε ∈ Ioi (0 : ℝ), μ.real {ω | s ≤ (Y ω).hermitianLambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (σ_sq + ε + T * s / 3)) := fun ε hε ↦ by
    have hε_pos : 0 < ε := hε
    set v : ℝ := σ_sq + ε; have hv_pos : 0 < v := by positivity
    set denom : ℝ := v + T * s / 3; have hdenom_pos : 0 < denom := by positivity
    set θ : ℝ := s / denom; have hθ_nn : 0 ≤ θ := div_nonneg hs.le hdenom_pos.le
    have hθT : θ * T < 3 := by
      rw [show θ * T = T * s / denom by simp only [θ]; ring, div_lt_iff₀ hdenom_pos]
      dsimp only [denom]; linarith
    let φ : Ω → ℝ := fun ω ↦ RCLike.re (exp (θ • Y ω)).trace
    have hφ_int := integrable_re_trace_exp_sum_of_hermitianLambdaMax_le hZ_ind hZ_meas hZ_herm
      hZ_int hZ_sq_int hZ_mean hT.le hZ_ub hθ_nn hθT
    have hφ_nn : 0 ≤ᵐ[μ] φ := hY_herm.mono fun _ hω ↦
      re_trace_exp_nonneg_of_isHermitian (isHermitian_smul_real hω θ)
    have hsub : {ω | s ≤ (Y ω).hermitianLambdaMax} ⊆
        {ω | Real.exp (θ * s) ≤ φ ω} ∪ {ω | ¬ (Y ω).IsHermitian} := fun ω hω ↦
      if hh : (Y ω).IsHermitian then Or.inl (exp_le_re_trace_exp_of_hermitianLambdaMax_ge hh
        hθ_nn hω) else Or.inr hh
    have hmarkov : Real.exp (θ * s) * μ.real {ω | s ≤ (Y ω).hermitianLambdaMax} ≤
        (Fintype.card d : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * T / 3))) * v) :=
      (mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
        (by simp [Measure.real, ae_iff.mp hY_herm]))) (Real.exp_nonneg _)).trans
        ((mul_meas_ge_le_integral_of_nonneg hφ_nn hφ_int _).trans
          ((integral_re_trace_exp_sum_le_of_hermitianLambdaMax_le hZ_ind hZ_meas hZ_herm hZ_int
            hZ_sq_int hZ_mean hT.le hZ_ub hθ_nn hθT).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (hσ.trans (by dsimp only [v]; linarith))
              (div_nonneg (sq_nonneg θ) (by linarith)))) (Nat.cast_nonneg _))))
    have h1sub : 1 - θ * T / 3 = v / denom := by
      dsimp only [θ, denom]; field_simp [hdenom_pos.ne']; ring
    have hexp_alg : -(θ * s) + (θ ^ 2 / (2 * (1 - θ * T / 3))) * v = -(s ^ 2 / 2) / denom := by
      rw [h1sub]; dsimp only [θ]; field_simp [hdenom_pos.ne', hv_pos.ne']; ring
    refine (le_div_iff₀' (Real.exp_pos (θ * s))).mpr hmarkov |>.trans_eq ?_
    rw [div_eq_mul_inv, mul_assoc, ← Real.exp_neg, ← Real.exp_add, add_comm, hexp_alg]
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (σ_sq + ε + T * s / 3))) 0 :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div ((continuousAt_const.add continuousAt_id).add continuousAt_const)
        (ne_of_gt (by positivity))))
  have htend : Tendsto
      (fun ε : ℝ ↦ (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (σ_sq + ε + T * s / 3)))
      (𝓝[>] 0) (𝓝 ((Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (σ_sq + T * s / 3)))) := by
    simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall h_eps)

/-- **Tropp's ambient-dimension one-sided Matrix Bernstein inequality (`ENNReal` measure form)**. -/
theorem measure_hermitianLambdaMax_sum_ge_le [Nonempty d]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T : ℝ} (hT : 0 < T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    {σ_sq : ℝ} (hσ : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ σ_sq) {s : ℝ} (hs : 0 < s) :
    μ {ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} ≤
      ENNReal.ofReal ((Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (σ_sq + T * s / 3))) :=
  (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr
    (probReal_hermitianLambdaMax_sum_ge_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int hZ_mean
      hT hZ_ub hσ hs)

/-- **Sub-Gaussian small-deviation regime** (`s ≤ σ_sq / T`) of one-sided Matrix Bernstein:
`μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} ≤ card d * exp (-3 * s ^ 2 / (8 * σ_sq))`.
-/
theorem probReal_hermitianLambdaMax_sum_ge_le_subgaussian [Nonempty d]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T : ℝ} (hT : 0 < T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    {σ_sq : ℝ} (hσ : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ σ_sq)
    {s : ℝ} (hs : 0 < s) (hs_le : s ≤ σ_sq / T) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-3 * s ^ 2 / (8 * σ_sq)) := by
  have hsT : s * T ≤ σ_sq := (le_div_iff₀ hT).mp hs_le
  have hσ_pos : 0 < σ_sq := (mul_pos hs hT).trans_le hsT
  refine (probReal_hermitianLambdaMax_sum_ge_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int hZ_mean
    hT hZ_ub hσ hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have h1 : (s ^ 2 / 2) / ((4 / 3) * σ_sq) ≤ (s ^ 2 / 2) / (σ_sq + T * s / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : (s ^ 2 / 2) / ((4 / 3) * σ_sq) = 3 * s ^ 2 / (8 * σ_sq) := by
    field_simp [hσ_pos.ne']; ring
  linarith [show -(s ^ 2 / 2) / (σ_sq + T * s / 3) = -((s ^ 2 / 2) / (σ_sq + T * s / 3)) by ring,
    show -3 * s ^ 2 / (8 * σ_sq) = -(3 * s ^ 2 / (8 * σ_sq)) by ring]

/-- **Sub-exponential large-deviation regime** (`σ_sq / T ≤ s`) of one-sided Matrix Bernstein:
`μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} ≤ card d * exp (-3 * s / (8 * T))`. -/
theorem probReal_hermitianLambdaMax_sum_ge_le_subexponential [Nonempty d]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_int : ∀ i ∈ s_idx, Integrable (Z i) μ)
    (hZ_sq_int : ∀ i ∈ s_idx, Integrable (fun ω ↦ (Z i ω) ^ 2) μ)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T : ℝ} (hT : 0 < T) (hZ_ub : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).hermitianLambdaMax ≤ T)
    {σ_sq : ℝ} (hσ : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ σ_sq)
    {s : ℝ} (hs : 0 < s) (hs_ge : σ_sq / T ≤ s) :
    μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-3 * s / (8 * T)) := by
  have hσ_nn : 0 ≤ σ_sq := (norm_nonneg _).trans hσ
  have hσ_le : σ_sq ≤ s * T := (div_le_iff₀ hT).mp hs_ge
  refine (probReal_hermitianLambdaMax_sum_ge_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int hZ_mean
    hT hZ_ub hσ hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  have h1 : (s ^ 2 / 2) / ((4 / 3) * (T * s)) ≤ (s ^ 2 / 2) / (σ_sq + T * s / 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : (s ^ 2 / 2) / ((4 / 3) * (T * s)) = 3 * s / (8 * T) := by
    field_simp [hs.ne', hT.ne']; ring
  linarith [show -(s ^ 2 / 2) / (σ_sq + T * s / 3) = -((s ^ 2 / 2) / (σ_sq + T * s / 3)) by ring,
    show -3 * s / (8 * T) = -(3 * s / (8 * T)) by ring]

/-- **Two-sided Euclidean operator-norm Matrix Bernstein inequality**: for independent centered
Hermitian `Z i` (`i ∈ s_idx`) on nonempty `d` with `‖Z i ω‖ ≤ T` a.e. (`0 < T`),
`‖∑ i ∈ s_idx, ∫ (Z i) ^ 2‖ ≤ σ_sq`, and `0 < s`,
`μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤ 2 * card d * exp (-(s^2 / 2) / (σ_sq + T * s / 3))`. -/
theorem probReal_norm_sum_ge_le_of_norm_le [Nonempty d]
    {Z : ι → Ω → Matrix d d 𝕜} (hZ_ind : iIndepFun Z μ) (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    {s_idx : Finset ι} (hZ_herm : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, (Z i ω).IsHermitian)
    (hZ_mean : ∀ i ∈ s_idx, ∫ ω, Z i ω ∂μ = 0)
    {T : ℝ} (hT : 0 < T) (hZ_bdd : ∀ i ∈ s_idx, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ T)
    {σ_sq : ℝ} (hσ : ‖∑ i ∈ s_idx, ∫ ω, (Z i ω) ^ 2 ∂μ‖ ≤ σ_sq) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-(s ^ 2 / 2) / (σ_sq + T * s / 3)) := by
  have hZ_int (i : ι) (hi : i ∈ s_idx) : Integrable (Z i) μ :=
    Integrable.of_bound (hZ_meas i).aestronglyMeasurable T (hZ_bdd i hi)
  have hZ_sq_int (i : ι) (hi : i ∈ s_idx) : Integrable (fun ω ↦ (Z i ω) ^ 2) μ :=
    Integrable.of_bound
      ((continuous_pow 2).measurable.comp_aemeasurable (hZ_meas i)).aestronglyMeasurable (T ^ 2)
      ((hZ_bdd i hi).mono fun _ hω ↦
        (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  have hpos := probReal_hermitianLambdaMax_sum_ge_le hZ_ind hZ_meas hZ_herm hZ_int hZ_sq_int
    hZ_mean hT (fun i hi ↦ (hZ_herm i hi).and (hZ_bdd i hi) |>.mono fun _ ⟨hh, hb⟩ ↦
      hh.hermitianLambdaMax_le_norm.trans hb) hσ hs
  have hneg := probReal_hermitianLambdaMax_sum_ge_le (Z := fun i ω ↦ -Z i ω)
    (hZ_ind.comp (fun _ M ↦ -M) (fun _ ↦ measurable_neg)) (fun i ↦ (hZ_meas i).neg)
    (fun i hi ↦ (hZ_herm i hi).mono fun _ hω ↦ hω.neg) (fun i hi ↦ (hZ_int i hi).neg)
    (fun i hi ↦ by simpa only [neg_sq] using hZ_sq_int i hi)
    (fun i hi ↦ by rw [integral_neg, hZ_mean i hi, neg_zero]) hT
    (fun i hi ↦ (hZ_herm i hi).and (hZ_bdd i hi) |>.mono fun _ ⟨hh, hb⟩ ↦
      hh.neg.hermitianLambdaMax_le_norm.trans (by simpa only [norm_neg] using hb))
    (by simpa only [neg_sq] using hσ) hs
  have hY_herm : ∀ᵐ ω ∂μ, (∑ i ∈ s_idx, Z i ω).IsHermitian :=
    ((ae_ball_iff s_idx.countable_toSet).mpr hZ_herm).mono fun _ ↦ isHermitian_finsetSum_rclike
  have hsub : {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ⊆
      ({ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} ∪
        {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).hermitianLambdaMax}) ∪
      {ω | ¬ (∑ i ∈ s_idx, Z i ω).IsHermitian} := fun ω hω ↦
    if hh : (∑ i ∈ s_idx, Z i ω).IsHermitian then Or.inl (by
      dsimp only [mem_ofPred_eq] at hω
      rwa [hh.l2_opNorm_eq_max_hermitianLambdaMax, le_max_iff, ← Finset.sum_neg_distrib] at hω)
    else Or.inr hh
  have hunion : μ.real {ω | s ≤ ‖∑ i ∈ s_idx, Z i ω‖} ≤
      μ.real {ω | s ≤ (∑ i ∈ s_idx, Z i ω).hermitianLambdaMax} +
        μ.real {ω | s ≤ (∑ i ∈ s_idx, -Z i ω).hermitianLambdaMax} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((by simp [Measure.real, ae_iff.mp hY_herm] : _ = _).trans_le (measureReal_union_le _ _)))
  linarith

end TailInequalities

/-! ### 4. Domain-Authentic Complex Pauli-Y and Asymmetric Sharpness Witnesses -/

section Witnesses

private def pauliYFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0

private lemma pauliYFin2_isHermitian : pauliYFin2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYFin2]

private lemma pauliYFin2_mul_self : pauliYFin2 * pauliYFin2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYFin2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliYFin2_norm_le_one : ‖pauliYFin2‖ ≤ 1 := by
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self pauliYFin2
  rw [pauliYFin2_isHermitian.eq, pauliYFin2_mul_self] at hsq
  nlinarith [l2_opNorm_one_le (n := Fin 2) (𝕜 := ℂ), norm_nonneg pauliYFin2]

private lemma pauliYFin2_hermitianLambdaMax : pauliYFin2.hermitianLambdaMax = 1 := by
  refine le_antisymm
    (pauliYFin2_isHermitian.hermitianLambdaMax_le_norm.trans pauliYFin2_norm_le_one) ?_
  have hle := (pauliYFin2_isHermitian.hermitianLambdaMax_le_iff_le_smul_one _).mp le_rfl
  let v : Fin 2 → ℂ := ![1, Complex.I]
  have hv : pauliYFin2 *ᵥ v = v := by
    ext i; fin_cases i <;> simp [pauliYFin2, v, mulVec, dotProduct, Fin.sum_univ_two]
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg v
  simp only [sub_mulVec, smul_mulVec, one_mulVec, hv, dotProduct_sub, dotProduct_smul,
    map_sub, RCLike.smul_re] at hq
  have hvv : RCLike.re (star v ⬝ᵥ v) = 2 := by simp [v, dotProduct, Fin.sum_univ_two]; norm_num
  rw [hvv] at hq; linarith

/-- **Complex Pauli-$Y$ Rademacher witness**: `Y = [[0, -i], [i, 0]] : Matrix (Fin 2) (Fin 2) ℂ`
satisfies `(Y 0 1).im ≠ 0`, `Y.IsHermitian`, `Y.hermitianLambdaMax = 1`, and the Rademacher random
matrix `Z` built from `(1 / 2) • (1 + Y)` on `Fin 2` has `(Z 0 0 0 1).im ≠ 0`, exact tail mass
`1 / 2`, and satisfies the one-sided Matrix Bernstein bound `≤ 2 * exp (-3 / 8)`. -/
theorem onesided_matrix_bernstein_pauliY_witness :
    let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0
    ∃ (μ : Measure (Fin 2)) (Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      IsProbabilityMeasure μ ∧ iIndepFun Z μ ∧
      (Y 0 1).im ≠ 0 ∧ Y.IsHermitian ∧ Y.hermitianLambdaMax = 1 ∧ (Z 0 0 0 1).im ≠ 0 ∧
      (∀ ω : Fin 2, (Z 0 ω).IsHermitian ∧ (Z 0 ω).hermitianLambdaMax ≤ 1) ∧
      ∫ ω, Z 0 ω ∂μ = 0 ∧ ‖∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ‖ = 1 ∧
      μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).hermitianLambdaMax} = 1 / 2 ∧
      μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).hermitianLambdaMax} ≤
        2 * Real.exp (-3 / 8) := by
  intro Y; have hY_eq : Y = pauliYFin2 := rfl
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ_unif : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have _ : IsProbabilityMeasure μ := hμ_unif.isProbabilityMeasure
  let P : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 + pauliYFin2)
  have hP_herm : P.IsHermitian :=
    isHermitian_smul_real (isHermitian_one.add pauliYFin2_isHermitian) (1 / 2)
  have hP_sq : P ^ 2 = P := by
    have h1Y : (1 + pauliYFin2) * (1 + pauliYFin2) = (2 : ℝ) • (1 + pauliYFin2) := by
      rw [mul_add, add_mul, add_mul, mul_one, mul_one, one_mul, pauliYFin2_mul_self,
        add_comm pauliYFin2 1, ← two_smul ℕ (1 + pauliYFin2), ← Nat.cast_smul_eq_nsmul ℝ]
      norm_cast
    dsimp only [P]; rw [sq, smul_mul_smul_comm, h1Y, smul_smul]; congr 1; norm_num
  have hP_psd : P.PosSemidef := hP_sq ▸ posSemidef_sq_of_isHermitian hP_herm
  have hP_ne : P ≠ 0 := fun h ↦ by have := congr_fun₂ h 0 0; simp [P, pauliYFin2] at this
  have hP_norm : ‖P‖ = 1 := by
    have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hP_herm.eq, ← sq, hP_sq] at hsq; nlinarith
  have hP_lam : P.hermitianLambdaMax = 1 := hP_psd.hermitianLambdaMax_eq_norm.trans hP_norm
  have hnegP_lam : (-P).hermitianLambdaMax ≤ 0 := by
    rw [hP_herm.neg.hermitianLambdaMax_le_iff_le_smul_one, zero_smul, Matrix.le_iff, zero_sub,
      neg_neg]; exact hP_psd
  let Z : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ω ↦ if ω = 0 then P else -P
  have hZ_herm (ω : Fin 2) : (Z 0 ω).IsHermitian ∧ (Z 0 ω).hermitianLambdaMax ≤ 1 := by
    fin_cases ω <;> [exact ⟨hP_herm, hP_lam.le⟩; exact ⟨hP_herm.neg, hnegP_lam.trans zero_le_one⟩]
  have hZ_mean : ∫ ω, Z 0 ω ∂μ = 0 := by
    simpa [Z, Fin.sum_univ_two] using hμ_unif.integral_comp (Z 0)
  have hZ_var : ∑ i : Fin 1, ∫ ω, (Z i ω) ^ 2 ∂μ = P := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [show (fun ω : Fin 2 ↦ (Z 0 ω) ^ 2) = fun _ ↦ P by ext ω; fin_cases ω <;> simp [Z, hP_sq],
      integral_const, probReal_univ, one_smul]
  have hprob : μ.real {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).hermitianLambdaMax} = 1 / 2 := by
    rw [show {ω : Fin 2 | 1 ≤ (∑ i : Fin 1, Z i ω).hermitianLambdaMax} = {0} by
      ext ω; rw [mem_ofPred_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        mem_singleton_iff]
      fin_cases ω <;> [simp [Z, hP_lam]; (simp [Z]; linarith)]]
    simpa only [preimage_id_eq, id_eq, Fintype.card_fin, Nat.cast_ofNat, one_div] using
      hμ_unif.measureReal_preimage_singleton (0 : Fin 2)
  have hbern := probReal_hermitianLambdaMax_sum_ge_le (Z := Z) iIndepFun.of_subsingleton
    (fun i ↦ (measurable_of_finite (Z i)).aemeasurable) (s_idx := Finset.univ)
    (fun i _ ↦ Eventually.of_forall fun ω ↦ by fin_cases i; exact (hZ_herm ω).1)
    (fun i _ ↦ Integrable.of_finite) (fun i _ ↦ Integrable.of_finite)
    (fun i _ ↦ by fin_cases i; exact hZ_mean) zero_lt_one
    (fun i _ ↦ Eventually.of_forall fun ω ↦ by fin_cases i; exact (hZ_herm ω).2)
    (σ_sq := 1) (by rw [hZ_var, hP_norm]) zero_lt_one
  refine ⟨μ, Z, inferInstance, iIndepFun.of_subsingleton, by simp [hY_eq, pauliYFin2],
    pauliYFin2_isHermitian, pauliYFin2_hermitianLambdaMax, by simp [Z, P, pauliYFin2], hZ_herm,
    hZ_mean, by rw [hZ_var, hP_norm], hprob, hbern.trans_eq ?_⟩
  rw [Fintype.card_fin, Nat.cast_ofNat]; congr 1; congr 1; norm_num

/-- **Asymmetric separation and hypothesis-sharpness witness**: on `Fin 11` with uniform measure,
`ZPos` (`-10 • 1` w.p. `1 / 11`, `+1 • 1` w.p. `10 / 11` on `Fin 1`) satisfies
`hermitianLambdaMax ≤ 1` while `‖ZPos 0 0‖ = 10 > 1`, whereas `ZNeg = -ZPos` has the same variance
`σ_sq = 10` yet violates `hermitianLambdaMax ≤ 1` and refutes the `T = 1` bound at `s = 10`
(`1 / 11 > exp (-15 / 4)`). -/
theorem onesided_strict_asymmetric_witness_and_sharpness :
    ∃ (μ : Measure (Fin 11)) (ZPos ZNeg : Fin 1 → Fin 11 → Matrix (Fin 1) (Fin 1) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun ZPos μ ∧ iIndepFun ZNeg μ ∧
      ∫ ω, ZPos 0 ω ∂μ = 0 ∧ ∫ ω, ZNeg 0 ω ∂μ = 0 ∧
      (∀ ω : Fin 11, (ZPos 0 ω).IsHermitian ∧ (ZPos 0 ω).hermitianLambdaMax ≤ 1) ∧
      ‖ZPos 0 0‖ = 10 ∧
      ‖∑ i : Fin 1, ∫ ω, (ZPos i ω) ^ 2 ∂μ‖ = 10 ∧
      ‖∑ i : Fin 1, ∫ ω, (ZNeg i ω) ^ 2 ∂μ‖ = 10 ∧
      μ.real {ω : Fin 11 | 10 ≤ (∑ i : Fin 1, ZPos i ω).hermitianLambdaMax} ≤
        Real.exp (-15 / 4) ∧
      μ.real {ω : Fin 11 | 10 ≤ (∑ i : Fin 1, ZNeg i ω).hermitianLambdaMax} = 1 / 11 ∧
      ¬ (μ.real {ω : Fin 11 | 10 ≤ (∑ i : Fin 1, ZNeg i ω).hermitianLambdaMax} ≤
        (Fintype.card (Fin 1) : ℝ) * Real.exp (-(10 ^ 2 / 2) / (10 + 1 * 10 / 3))) := by
  let μ : Measure (Fin 11) := (11 : ℝ≥0∞)⁻¹ • Measure.count
  have hμ_unif : IsUniformFintype (id : Fin 11 → Fin 11) μ :=
    isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
  have _ : IsProbabilityMeasure μ := hμ_unif.isProbabilityMeasure
  let ZPos : Fin 1 → Fin 11 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ ω ↦ if ω = 0 then (-10 : ℝ) • 1 else (1 : ℝ) • 1
  let ZNeg : Fin 1 → Fin 11 → Matrix (Fin 1) (Fin 1) ℝ := fun i ω ↦ -ZPos i ω
  have hnorm_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← PosDef.one.posSemidef.hermitianLambdaMax_eq_norm, hermitianLambdaMax_one]
  have hZPos_herm (ω : Fin 11) :
      (ZPos 0 ω).IsHermitian ∧ (ZPos 0 ω).hermitianLambdaMax ≤ 1 := by
    have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := isHermitian_one
    by_cases h0 : ω = 0
    · subst h0; simp only [ZPos, ↓reduceIte]
      have h10 := isHermitian_smul_real hI (-10)
      refine ⟨h10, (h10.hermitianLambdaMax_le_iff_le_smul_one 1).mpr ?_⟩
      rw [Matrix.le_iff, ← sub_smul]; exact PosDef.one.posSemidef.smul (by norm_num)
    · simp [ZPos, h0]
  have hsum_ite (a b : ℝ) : (∑ ω : Fin 11, (if ω = 0 then a else b)) = a + 10 * b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 11)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.sum_congr rfl fun ω hω ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hω),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hZPos_mean : ∫ ω, ZPos 0 ω ∂μ = 0 := by
    have hc : ∫ ω, ZPos 0 ω ∂μ = (11 : ℝ)⁻¹ • ∑ ω : Fin 11, ZPos 0 ω := by
      simpa only [id_eq, Fintype.card_fin, Nat.cast_ofNat] using hμ_unif.integral_comp (ZPos 0)
    have hsum : ∑ ω : Fin 11, ZPos 0 ω =
        (∑ ω : Fin 11, (if ω = 0 then (-10 : ℝ) else 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp [ZPos, *]
    rw [hc, hsum, hsum_ite, show (-10 : ℝ) + 10 * 1 = 0 by norm_num, zero_smul, smul_zero]
  have hZNeg_mean : ∫ ω, ZNeg 0 ω ∂μ = 0 := by simp only [ZNeg, integral_neg, hZPos_mean, neg_zero]
  have hZPos_var : ∑ i : Fin 1, ∫ ω, (ZPos i ω) ^ 2 ∂μ = (10 : ℝ) • 1 := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hc : ∫ ω, (ZPos 0 ω) ^ 2 ∂μ = (11 : ℝ)⁻¹ • ∑ ω : Fin 11, (ZPos 0 ω) ^ 2 := by
      simpa only [id_eq, Fintype.card_fin, Nat.cast_ofNat] using
        hμ_unif.integral_comp (fun ω ↦ (ZPos 0 ω) ^ 2)
    have hsq : ∑ ω : Fin 11, (ZPos 0 ω) ^ 2 =
        (∑ ω : Fin 11, (if ω = 0 then (100 : ℝ) else 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h0 : ω = 0
      · simp [ZPos, h0, smul_pow]; norm_num
      · simp [ZPos, h0]
    rw [hc, hsq, hsum_ite, smul_smul]; congr 1; norm_num
  have hZPos_vnorm : ‖∑ i : Fin 1, ∫ ω, (ZPos i ω) ^ 2 ∂μ‖ = 10 := by
    rw [hZPos_var, norm_smul, hnorm_one]; norm_num
  have hZNeg_vnorm : ‖∑ i : Fin 1, ∫ ω, (ZNeg i ω) ^ 2 ∂μ‖ = 10 := by
    simpa only [ZNeg, neg_sq] using hZPos_vnorm
  have hbern_pos := probReal_hermitianLambdaMax_sum_ge_le (Z := ZPos) iIndepFun.of_subsingleton
    (fun i ↦ (measurable_of_finite (ZPos i)).aemeasurable) (s_idx := Finset.univ)
    (fun i _ ↦ Eventually.of_forall fun ω ↦ by fin_cases i; exact (hZPos_herm ω).1)
    (fun i _ ↦ Integrable.of_finite) (fun i _ ↦ Integrable.of_finite)
    (fun i _ ↦ by fin_cases i; exact hZPos_mean) zero_lt_one
    (fun i _ ↦ Eventually.of_forall fun ω ↦ by fin_cases i; exact (hZPos_herm ω).2)
    (σ_sq := 10) hZPos_vnorm.le (s := 10) (by norm_num)
  have hprob_neg : μ.real {ω : Fin 11 | 10 ≤ (∑ i : Fin 1, ZNeg i ω).hermitianLambdaMax} =
      1 / 11 := by
    rw [show {ω : Fin 11 | 10 ≤ (∑ i : Fin 1, ZNeg i ω).hermitianLambdaMax} = {0} by
      ext ω; rw [mem_ofPred_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        mem_singleton_iff]
      by_cases h0 : ω = 0
      · subst h0; simp only [ZNeg, ZPos, ↓reduceIte, neg_smul, neg_neg]
        rw [isHermitian_one.hermitianLambdaMax_smul_of_nonneg (by norm_num),
          hermitianLambdaMax_one, mul_one]
        exact ⟨fun _ ↦ by simp, fun _ ↦ le_rfl⟩
      · have hite : ZNeg 0 ω = (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          simp [ZNeg, ZPos, h0]
        rw [hite]
        have hneg1 : (-1 : Matrix (Fin 1) (Fin 1) ℝ).hermitianLambdaMax ≤ -1 :=
          (isHermitian_one.neg.hermitianLambdaMax_le_iff_le_smul_one (-1)).mpr (by simp)
        exact ⟨fun h ↦ absurd h (by linarith), fun h ↦ absurd h h0⟩]
    simpa only [preimage_id_eq, id_eq, Fintype.card_fin, Nat.cast_ofNat, one_div] using
      hμ_unif.measureReal_preimage_singleton (0 : Fin 11)
  have hrefute : ¬ ((1 / 11 : ℝ) ≤
      (Fintype.card (Fin 1) : ℝ) * Real.exp (-(10 ^ 2 / 2) / (10 + 1 * 10 / 3))) := by
    rw [Fintype.card_fin, Nat.cast_one, one_mul,
      show -(10 ^ 2 / 2 : ℝ) / (10 + 1 * 10 / 3) = -(15 / 4 : ℝ) by norm_num, Real.exp_neg]
    intro hle
    have hexp : (377 / 32 : ℝ) ≤ Real.exp (15 / 4 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 4) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; linarith
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (15 / 4 : ℝ))
    rw [inv_mul_cancel₀ (Real.exp_pos (15 / 4 : ℝ)).ne'] at hmul; linarith
  refine ⟨μ, ZPos, ZNeg, inferInstance, iIndepFun.of_subsingleton, iIndepFun.of_subsingleton,
    hZPos_mean, hZNeg_mean, hZPos_herm,
    by simp only [ZPos, ↓reduceIte, norm_smul, hnorm_one]; norm_num,
    hZPos_vnorm, hZNeg_vnorm, hbern_pos.trans_eq (by
      rw [Fintype.card_fin, Nat.cast_one, one_mul]; congr 1; norm_num),
    hprob_neg, by rwa [hprob_neg]⟩

end Witnesses

end Matrix
