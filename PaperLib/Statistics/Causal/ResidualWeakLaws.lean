module

public import PaperLib.Statistics.Causal.RegressionAdjustmentCLT

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Within-Arm Linear Residual and Leverage Weak Laws Under Complete Randomization

Within-arm linear regression residuals, quadratic variance expansion, exact identification with
Neyman, Fisher (additive), and Lin (fully interacted) OLS residuals, Markov `O_P(1) * o_P(1)`
product bounds, subset fourth-moment inequalities, and within-arm empirical residual second-moment
and leverage-moment weak laws of large numbers (WLLN) under completely randomized experiments (CRE)
and standard Lean axioms.

All declarations are universe-polymorphic over filter indices `ι`, finite populations `U k`, and
finite covariate indices `J` (including empty `J`).

## Main declarations

- `ProbabilityTheory.armLinResidual`, `ProbabilityTheory.armLinResidual_def`,
  `ProbabilityTheory.armLinResidual_apply`, `ProbabilityTheory.subMean_sq_armLinResidual`,
  `ProbabilityTheory.neymanResidual_eq_armLinResidual_mem`,
  `ProbabilityTheory.neymanResidual_eq_armLinResidual_notMem`,
  `ProbabilityTheory.fisherResidual_eq_armLinResidual_mem`,
  `ProbabilityTheory.fisherResidual_eq_armLinResidual_notMem`,
  `ProbabilityTheory.linResidual_eq_armLinResidual_mem`,
  `ProbabilityTheory.linResidual_eq_armLinResidual_notMem`: within-arm linear regression residual,
  quadratic variance representation, and exact identification with Neyman, Fisher, and Lin OLS
  residuals on treated and control arms.
- `ProbabilityTheory.tendstoInProb_zero_of_abs_le_mul`,
  `ProbabilityTheory.subMean_centered_pow_four_le`,
  `ProbabilityTheory.finPopVar_le_of_fourth_moment_bdd`: `O_P(1) * o_P(1) = o_P(1)` Markov product
  lemma, centered fourth-moment subset bound, and second-moment bound from fourth moments.
- `ProbabilityTheory.tendstoInProb_subMean_sq_armLinResidual_treated`,
  `ProbabilityTheory.tendstoInProb_subMean_sq_armLinResidual_control`,
  `ProbabilityTheory.tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_treated`,
  `ProbabilityTheory.tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_control`,
  `ProbabilityTheory.tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_treated`,
  `ProbabilityTheory.tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_control`: within-arm
  empirical residual second-moment and leverage-moment WLLNs.
-/

public section

open Filter Finset MeasureTheory Matrix Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.Elementwise

namespace ProbabilityTheory

/-! ### 1. Within-Arm Linear Residuals and OLS Residual Identifications -/

section ArmLinResidual

variable {U J : Type*}

/-- Within-subset linear regression residual `(Y i - subMean T Y) - (x i - subVecMean T x) ⬝ᵥ γ`.
-/
noncomputable def armLinResidual [Fintype J] (T : Finset U) (x : U → (J → ℝ))
    (Y : U → ℝ) (γ : J → ℝ) (i : U) : ℝ :=
  (Y i - subMean T Y) - (x i - subVecMean T x) ⬝ᵥ γ

/-- Definitional formula for `ProbabilityTheory.armLinResidual`. -/
theorem armLinResidual_def [Fintype J] (T : Finset U) (x : U → (J → ℝ)) (Y : U → ℝ)
    (γ : J → ℝ) :
    armLinResidual T x Y γ = fun i ↦ (Y i - subMean T Y) - (x i - subVecMean T x) ⬝ᵥ γ := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.armLinResidual`. -/
@[simp] theorem armLinResidual_apply [Fintype J] (T : Finset U) (x : U → (J → ℝ))
    (Y : U → ℝ) (γ : J → ℝ) (i : U) :
    armLinResidual T x Y γ i = (Y i - subMean T Y) - (x i - subVecMean T x) ⬝ᵥ γ := by
  rfl

/-- Exact algebraic expansion of the within-subset average squared linear residual in terms of
`limAdjustedVar` and the empirical subset second moments `(subVecCov T x x, subCov T x Y,
subCov T Y Y)`. -/
theorem subMean_sq_armLinResidual [Fintype J] {T : Finset U} (_hT : T.Nonempty)
    (x : U → (J → ℝ)) (Y : U → ℝ) (γ : J → ℝ) :
    subMean T (fun i ↦ armLinResidual T x Y γ i ^ 2) =
      limAdjustedVar (subVecCov T x x) (fun j ↦ subCov T (fun i ↦ x i j) Y)
        (subCov T Y Y) γ := by
  simp only [armLinResidual_apply, limAdjustedVar_apply, subMean_apply, subCov_apply,
    subVecCov_apply, subVecMean_apply, dotProduct, Matrix.mulVec, Pi.sub_apply]
  have hterm : ∀ i ∈ T,
      ((Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r) -
        ∑ j : J, (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) * γ j) ^ 2 =
      (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r) ^ 2 -
        2 * ∑ j : J, γ j * ((x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r)) +
        ∑ j : J, ∑ m : J, γ j * ((x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m) * γ m) := by
    intro i _
    set dy : ℝ := Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r
    set dx : J → ℝ := fun j ↦ x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j
    have hs1 : ∑ j : J, dx j * γ j = ∑ j : J, γ j * dx j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hs2 : (∑ j : J, γ j * dx j) ^ 2 =
        ∑ j : J, ∑ m : J, γ j * (dx j * dx m * γ m) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hs3 : 2 * (∑ j : J, γ j * dx j) * dy =
        2 * ∑ j : J, γ j * (dx j * dy) := by
      have hmul : (∑ j : J, γ j * dx j) * dy = ∑ j : J, γ j * (dx j * dy) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      linarith
    rw [hs1, show (dy - ∑ j : J, γ j * dx j) ^ 2 =
      dy ^ 2 - 2 * (∑ j : J, γ j * dx j) * dy + (∑ j : J, γ j * dx j) ^ 2 by ring, hs2, hs3]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_comm (s := T) (t := Finset.univ)]
  have hquad : (T.card : ℝ)⁻¹ * ∑ i ∈ T, ∑ j : J, ∑ m : J,
      γ j * ((x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
        (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m) * γ m) =
      ∑ j : J, γ j * ∑ m : J, ((T.card : ℝ)⁻¹ * ∑ i ∈ T,
        (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
        (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m)) * γ m := by
    rw [Finset.sum_comm (s := T) (t := Finset.univ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsw : ∑ i ∈ T, ∑ m : J, γ j * ((x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m) * γ m) =
        ∑ m : J, (γ j * γ m) * ∑ i ∈ T, (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hms := Finset.mul_sum T (fun i ↦ (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
        (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m)) (γ j * γ m)
      rw [hms]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hpull1 := Finset.mul_sum (Finset.univ : Finset J)
      (fun m ↦ (γ j * γ m) * ∑ i ∈ T, (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
        (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m)) (T.card : ℝ)⁻¹
    have hpull2 := Finset.mul_sum (Finset.univ : Finset J)
      (fun m ↦ ((T.card : ℝ)⁻¹ * ∑ i ∈ T, (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
        (x i m - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r m)) * γ m) (γ j)
    rw [hsw, hpull1, hpull2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hcross : (T.card : ℝ)⁻¹ * (2 * ∑ j : J, ∑ i ∈ T,
      γ j * ((x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
        (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r))) =
      2 * ∑ j : J, γ j * ((T.card : ℝ)⁻¹ * ∑ i ∈ T,
        (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
        (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r)) := by
    have hpull : ∀ j : J, ∑ i ∈ T,
        γ j * ((x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r)) =
        γ j * ∑ i ∈ T, (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r) :=
      fun j ↦ (Finset.mul_sum _ _ _).symm
    have hsum_eq : ∑ j : J, ∑ i ∈ T,
        γ j * ((x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r)) =
        ∑ j : J, γ j * ∑ i ∈ T, (x i j - (T.card : ℝ)⁻¹ * ∑ r ∈ T, x r j) *
          (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r) :=
      Finset.sum_congr rfl fun j _ ↦ hpull j
    rw [hsum_eq, ← mul_assoc, mul_comm ((T.card : ℝ)⁻¹) 2, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [mul_add, mul_sub, hcross, hquad]
  have hsq : ∀ i ∈ T, (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r) *
      (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r) =
      (Y i - (T.card : ℝ)⁻¹ * ∑ r ∈ T, Y r) ^ 2 := fun i _ ↦ (sq _).symm
  rw [Finset.sum_congr rfl hsq]

variable [Fintype U] [DecidableEq U]

/-- On the treated arm `i ∈ S`, the Neyman OLS residual equals `armLinResidual S x Y 0 i`. -/
theorem neymanResidual_eq_armLinResidual_mem [Fintype J] {S : Finset U} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (x : U → (J → ℝ)) (Y : U → ℝ) {i : U} (hi : i ∈ S) :
    multipleOlsResidual (neymanDesign S) Y i = armLinResidual S x Y 0 i := by
  have h := neymanResidual_eq hS hSc Y i
  simp only [hi, ↓reduceIte] at h
  rw [h, armLinResidual_apply, dotProduct_zero, sub_zero]

/-- On the control arm `i ∈ Sᶜ`, the Neyman OLS residual equals `armLinResidual Sᶜ x Y 0 i`. -/
theorem neymanResidual_eq_armLinResidual_notMem [Fintype J] {S : Finset U} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (x : U → (J → ℝ)) (Y : U → ℝ) {i : U} (hi : i ∈ Sᶜ) :
    multipleOlsResidual (neymanDesign S) Y i = armLinResidual Sᶜ x Y 0 i := by
  have h := neymanResidual_eq hS hSc Y i
  simp only [Finset.mem_compl.mp hi, ↓reduceIte] at h
  rw [h, armLinResidual_apply, dotProduct_zero, sub_zero]

/-- On the treated arm `i ∈ S`, the Fisher OLS residual equals
`armLinResidual S x Y (fisherSampleSlope S x Y) i`. -/
theorem fisherResidual_eq_armLinResidual_mem [Fintype J] [DecidableEq J] {S : Finset U}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : U → (J → ℝ)}
    (hdet : IsUnit (pooledSubVecCov S x).det) (Y : U → ℝ) {i : U} (hi : i ∈ S) :
    multipleOlsResidual (fisherDesign S x) Y i =
      armLinResidual S x Y (fisherSampleSlope S x Y) i := by
  have h := fisherResidual_eq hS hSc hdet Y i
  simp only [hi, ↓reduceIte] at h
  rw [h, armLinResidual_apply]

/-- On the control arm `i ∈ Sᶜ`, the Fisher OLS residual equals
`armLinResidual Sᶜ x Y (fisherSampleSlope S x Y) i`. -/
theorem fisherResidual_eq_armLinResidual_notMem [Fintype J] [DecidableEq J] {S : Finset U}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : U → (J → ℝ)}
    (hdet : IsUnit (pooledSubVecCov S x).det) (Y : U → ℝ) {i : U} (hi : i ∈ Sᶜ) :
    multipleOlsResidual (fisherDesign S x) Y i =
      armLinResidual Sᶜ x Y (fisherSampleSlope S x Y) i := by
  have h := fisherResidual_eq hS hSc hdet Y i
  simp only [Finset.mem_compl.mp hi, ↓reduceIte] at h
  rw [h, armLinResidual_apply]

/-- On the treated arm `i ∈ S`, the Lin OLS residual equals
`armLinResidual S x Y (subOlsSlope S x Y) i`. -/
theorem linResidual_eq_armLinResidual_mem [Fintype J] [DecidableEq J] {S : Finset U}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : U → (J → ℝ)}
    (hdetS : IsUnit (subVecCov S x x).det) (hdetSc : IsUnit (subVecCov Sᶜ x x).det)
    (Y : U → ℝ) {i : U} (hi : i ∈ S) :
    multipleOlsResidual (linDesign S x) Y i = armLinResidual S x Y (subOlsSlope S x Y) i := by
  have h := linResidual_eq hS hSc hdetS hdetSc Y i
  simp only [hi, ↓reduceIte] at h
  rw [h, armLinResidual_apply]

/-- On the control arm `i ∈ Sᶜ`, the Lin OLS residual equals
`armLinResidual Sᶜ x Y (subOlsSlope Sᶜ x Y) i`. -/
theorem linResidual_eq_armLinResidual_notMem [Fintype J] [DecidableEq J] {S : Finset U}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {x : U → (J → ℝ)}
    (hdetS : IsUnit (subVecCov S x x).det) (hdetSc : IsUnit (subVecCov Sᶜ x x).det)
    (Y : U → ℝ) {i : U} (hi : i ∈ Sᶜ) :
    multipleOlsResidual (linDesign S x) Y i = armLinResidual Sᶜ x Y (subOlsSlope Sᶜ x Y) i := by
  have h := linResidual_eq hS hSc hdetS hdetSc Y i
  simp only [Finset.mem_compl.mp hi, ↓reduceIte] at h
  rw [h, armLinResidual_apply]

end ArmLinResidual

/-! ### 2. Markov `O_P(1) * o_P(1)` Product Bound and Fourth-Moment Subset Inequalities -/

section MomentBounds

/-- If `|X k ω| ≤ A k ω * B k ω` almost everywhere under probability measures `μ k`, where `A k ≥ 0`
has eventually bounded expectation along `l` (`O_P(1)`) and `B k →ₚ 0` along `l` (`o_P(1)`), then
`X k →ₚ 0` along `l`. -/
theorem tendstoInProb_zero_of_abs_le_mul {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : (k : ι) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (μ k)] {X A B : (k : ι) → Ω k → ℝ} {l : Filter ι} {K : ℝ}
    (hA_nonneg : ∀ k ω, 0 ≤ A k ω) (hB_nonneg : ∀ k ω, 0 ≤ B k ω)
    (hle : ∀ k, ∀ᵐ ω ∂(μ k), |X k ω| ≤ A k ω * B k ω)
    (hA_int : ∀ k, Integrable (A k) (μ k))
    (hA_bdd : ∀ᶠ k in l, ∫ ω, A k ω ∂(μ k) ≤ K)
    (hB : tendstoInProb μ B l 0) :
    tendstoInProb μ X l 0 := by
  refine tendstoInProb_iff.mpr fun ε hε ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  set K' : ℝ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  set M : ℝ := K' * (3 / δ)
  have hM_pos : 0 < M := mul_pos hK'_pos (div_pos (by norm_num) hδ)
  have hB_ev := Metric.tendsto_nhds.mp (tendstoInProb_iff.mp hB (ε / M) (div_pos hε hM_pos))
    (δ / 3) (div_pos hδ (by norm_num))
  filter_upwards [hA_bdd, hB_ev] with k hkK hkB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω : Ω k | ε ≤ dist (X k ω) 0} ⊆
      {ω : Ω k | M ≤ A k ω} ∪ {ω : Ω k | ε / M ≤ dist (B k ω) 0} ∪
        {ω : Ω k | ¬ (|X k ω| ≤ A k ω * B k ω)} := by
    intro ω hω
    by_cases hbad : |X k ω| ≤ A k ω * B k ω
    · by_cases hA : M ≤ A k ω
      · exact Or.inl (Or.inl hA)
      · push Not at hA
        refine Or.inl (Or.inr ?_)
        simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hB_nonneg k ω)] at hω ⊢
        rw [div_le_iff₀' hM_pos]
        calc ε ≤ |X k ω| := hω
          _ ≤ A k ω * B k ω := hbad
          _ ≤ M * B k ω := mul_le_mul_of_nonneg_right hA.le (hB_nonneg k ω)
    · exact Or.inr hbad
  have hnull : (μ k).real {ω : Ω k | ¬ (|X k ω| ≤ A k ω * B k ω)} = 0 := by
    rw [measureReal_def, ae_iff.mp (hle k), ENNReal.toReal_zero]
  have hmarkov : (μ k).real {ω : Ω k | M ≤ A k ω} ≤ δ / 3 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all (μ k) (hA_nonneg k)) (hA_int k) M
    have hm' : M * (μ k).real {ω : Ω k | M ≤ A k ω} ≤ K' := by
      have h1 : (μ k).real {ω : Ω k | M ≤ A k ω} * M ≤ ∫ ω, A k ω ∂(μ k) := by
        simpa [measureReal_def, mul_comm] using hm
      linarith [le_max_left K 1]
    have hdiv : (μ k).real {ω : Ω k | M ≤ A k ω} ≤ K' / M := (le_div_iff₀' hM_pos).mpr hm'
    have hKM : K' / M = δ / 3 := by
      dsimp only [M]
      field_simp [hK'_pos.ne', hδ.ne']
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hkB
  have h1 : (μ k).real {ω : Ω k | ε ≤ dist (X k ω) 0} ≤
      (μ k).real ({ω : Ω k | M ≤ A k ω} ∪ {ω : Ω k | ε / M ≤ dist (B k ω) 0} ∪
        {ω : Ω k | ¬ (|X k ω| ≤ A k ω * B k ω)}) :=
    measureReal_mono hsub
  have h2 : (μ k).real ({ω : Ω k | M ≤ A k ω} ∪ {ω : Ω k | ε / M ≤ dist (B k ω) 0} ∪
        {ω : Ω k | ¬ (|X k ω| ≤ A k ω * B k ω)}) ≤
      (μ k).real {ω : Ω k | M ≤ A k ω} + (μ k).real {ω : Ω k | ε / M ≤ dist (B k ω) 0} +
        (μ k).real {ω : Ω k | ¬ (|X k ω| ≤ A k ω * B k ω)} :=
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  linarith

/-- Centered fourth-moment bound on any nonempty finite subset `S`:
`subMean S (fun i ↦ (u i - subMean S u) ^ 4) ≤ 16 * subMean S (fun i ↦ u i ^ 4)`. -/
theorem subMean_centered_pow_four_le {U : Type*} {S : Finset U} (hS : S.Nonempty)
    (u : U → ℝ) :
    subMean S (fun i ↦ (u i - subMean S u) ^ 4) ≤ 16 * subMean S (fun i ↦ u i ^ 4) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hS_ne : (S.card : ℝ) ≠ 0 := hS_pos.ne'
  have hcs1 : (∑ i ∈ S, u i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, u i ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs2 : (∑ i ∈ S, u i ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (u i ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hmean4 : (subMean S u) ^ 4 ≤ subMean S (fun i ↦ u i ^ 4) := by
    have hpow : ∑ i ∈ S, (u i ^ 2) ^ 2 = ∑ i ∈ S, u i ^ 4 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 : (∑ i ∈ S, u i) ^ 4 ≤ (S.card : ℝ) ^ 3 * ∑ i ∈ S, u i ^ 4 := by
      calc (∑ i ∈ S, u i) ^ 4 = ((∑ i ∈ S, u i) ^ 2) ^ 2 := by ring
        _ ≤ ((S.card : ℝ) * ∑ i ∈ S, u i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (S.card : ℝ) ^ 2 * (∑ i ∈ S, u i ^ 2) ^ 2 := by ring
        _ ≤ (S.card : ℝ) ^ 2 * ((S.card : ℝ) * ∑ i ∈ S, (u i ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (S.card : ℝ) ^ 3 * ∑ i ∈ S, u i ^ 4 := by rw [hpow]; ring
    simp only [subMean_apply]
    have hstep : ((S.card : ℝ)⁻¹ * ∑ i ∈ S, u i) ^ 4 ≤
        ((S.card : ℝ)⁻¹) ^ 4 * ((S.card : ℝ) ^ 3 * ∑ i ∈ S, u i ^ 4) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsimp : ((S.card : ℝ)⁻¹) ^ 4 * ((S.card : ℝ) ^ 3 * ∑ i ∈ S, u i ^ 4) =
        (S.card : ℝ)⁻¹ * ∑ i ∈ S, u i ^ 4 := by
      field_simp [hS_ne]
    linarith
  have hsum_le : ∑ i ∈ S, (u i - subMean S u) ^ 4 ≤ ∑ i ∈ S, 8 * (u i ^ 4 + (subMean S u) ^ 4) :=
    Finset.sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg (u i + subMean S u), sq_nonneg (u i ^ 2 - (subMean S u) ^ 2),
        sq_nonneg ((u i - subMean S u) ^ 2 - 2 * (u i ^ 2 + (subMean S u) ^ 2))]
  have havg : (S.card : ℝ)⁻¹ * ∑ i ∈ S, 8 * (u i ^ 4 + (subMean S u) ^ 4) =
      8 * subMean S (fun i ↦ u i ^ 4) + 8 * (subMean S u) ^ 4 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc, mul_comm ((S.card : ℝ)⁻¹) 8, mul_assoc, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hS_ne, one_mul, mul_add, ← subMean_apply]
  have hbound1 : subMean S (fun i ↦ (u i - subMean S u) ^ 4) ≤
      8 * subMean S (fun i ↦ u i ^ 4) + 8 * (subMean S u) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS_pos.le)
    rw [← subMean_apply (u := fun i ↦ (u i - subMean S u) ^ 4)] at hmul
    exact hmul.trans_eq havg
  linarith

/-- Bounding finite-population variance by fourth moments when `2 ≤ Fintype.card U`:
if `finPopMean (fun i ↦ u i ^ 4) ≤ C`, then `finPopVar u ≤ 2 * (1 + max C 0)`. -/
theorem finPopVar_le_of_fourth_moment_bdd {U : Type*} [Fintype U] (hU : 2 ≤ Fintype.card U)
    (u : U → ℝ) {C : ℝ} (hu4 : finPopMean (fun i ↦ u i ^ 4) ≤ C) :
    finPopVar u ≤ 2 * (1 + max C 0) := by
  have _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hN1_pos : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
    linarith
  have h2 : finPopMean (fun i ↦ u i ^ 2) ≤ 1 + max C 0 := by
    have hle : finPopMean (fun i ↦ u i ^ 2) ≤
        finPopMean ((fun _ : U ↦ (1 : ℝ)) + fun i ↦ u i ^ 4) := by
      simp only [finPopMean_apply, Pi.add_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      nlinarith [sq_nonneg (u i ^ 2 - 1)]
    rw [finPopMean_add, finPopMean_const] at hle
    linarith [le_max_left C 0]
  have hvar_le : finPopVar u ≤ 2 * finPopMean (fun i ↦ u i ^ 2) := by
    have hid := finPopCov_eq_finPopMean_mul_sub hU u u
    rw [finPopCov_self] at hid
    have hN_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hratio : (Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hN1_pos]
      have : (2 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hU
      linarith
    have hmul_eq : finPopVar u = ((Fintype.card U : ℝ) / ((Fintype.card U : ℝ) - 1)) *
        (finPopMean (u * u) - finPopMean u * finPopMean u) := by
      rw [← hid]
      field_simp [hN_pos.ne', hN1_pos.ne']
    have hdiff_le : finPopMean (u * u) - finPopMean u * finPopMean u ≤
        finPopMean (fun i ↦ u i ^ 2) := by
      rw [show u * u = fun i ↦ u i ^ 2 from funext fun i ↦ (sq (u i)).symm]
      linarith [mul_self_nonneg (finPopMean u)]
    have hdiff_nn : 0 ≤ finPopMean (u * u) - finPopMean u * finPopMean u := by
      have h1 : 0 ≤ (((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ)) * finPopVar u :=
        mul_nonneg (div_nonneg hN1_pos.le hN_pos.le) (finPopVar_nonneg u)
      linarith
    rw [hmul_eq]
    exact (mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hN_pos.le hN1_pos.le)).trans
      (mul_le_mul_of_nonneg_right hratio (hdiff_nn.trans hdiff_le))
  linarith

end MomentBounds

/-! ### 3. Within-Arm Empirical Residual Second-Moment and Leverage-Moment WLLNs -/

section ResidualWeakLaws

private lemma subCov_observedOutcome_treated' {U : Type*} [DecidableEq U]
    (S : Finset U) (u Y₀ Y₁ : U → ℝ) :
    subCov S u (observedOutcome S Y₀ Y₁) = subCov S u Y₁ := by
  have hm : subMean S (observedOutcome S Y₀ Y₁) = subMean S Y₁ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_mem Y₀ Y₁ hi
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by rw [observedOutcome_of_mem Y₀ Y₁ hi]

private lemma subCov_observedOutcome_control' {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (u Y₀ Y₁ : U → ℝ) :
    subCov Sᶜ u (observedOutcome S Y₀ Y₁) = subCov Sᶜ u Y₀ := by
  have hm : subMean Sᶜ (observedOutcome S Y₀ Y₁) = subMean Sᶜ Y₀ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)]

private lemma subCov_observedOutcome_self_treated {U : Type*} [DecidableEq U]
    (S : Finset U) (Y₀ Y₁ : U → ℝ) :
    subCov S (observedOutcome S Y₀ Y₁) (observedOutcome S Y₀ Y₁) = subCov S Y₁ Y₁ := by
  have hm : subMean S (observedOutcome S Y₀ Y₁) = subMean S Y₁ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_mem Y₀ Y₁ hi
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by rw [observedOutcome_of_mem Y₀ Y₁ hi]

private lemma subCov_observedOutcome_self_control {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (Y₀ Y₁ : U → ℝ) :
    subCov Sᶜ (observedOutcome S Y₀ Y₁) (observedOutcome S Y₀ Y₁) = subCov Sᶜ Y₀ Y₀ := by
  have hm : subMean Sᶜ (observedOutcome S Y₀ Y₁) = subMean Sᶜ Y₀ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ hi ↦ observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)
  simp only [subCov_apply, hm]; congr 1
  exact Finset.sum_congr rfl fun _ hi ↦ by
    rw [observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)]

private lemma armLinResidual_observedOutcome_mem {U J : Type*} [Fintype J] [DecidableEq U]
    (S : Finset U) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) (γ : J → ℝ) {i : U} (hi : i ∈ S) :
    armLinResidual S x (observedOutcome S Y₀ Y₁) γ i = armLinResidual S x Y₁ γ i := by
  have hm : subMean S (observedOutcome S Y₀ Y₁) = subMean S Y₁ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ h ↦ observedOutcome_of_mem Y₀ Y₁ h
  simp only [armLinResidual_apply, hm, observedOutcome_of_mem Y₀ Y₁ hi]

private lemma armLinResidual_observedOutcome_notMem {U J : Type*} [Fintype U] [Fintype J]
    [DecidableEq U] (S : Finset U) (x : U → (J → ℝ)) (Y₀ Y₁ : U → ℝ) (γ : J → ℝ)
    {i : U} (hi : i ∈ Sᶜ) :
    armLinResidual Sᶜ x (observedOutcome S Y₀ Y₁) γ i = armLinResidual Sᶜ x Y₀ γ i := by
  have hm : subMean Sᶜ (observedOutcome S Y₀ Y₁) = subMean Sᶜ Y₀ := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun _ h ↦ observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp h)
  simp only [armLinResidual_apply, hm, observedOutcome_of_notMem Y₀ Y₁ (Finset.mem_compl.mp hi)]

private lemma eventually_finPopMean_coord_pow_four_le' {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] {x : (k : ι) → U k → (J → ℝ)}
    {l : Filter ι} {u₀ : ℝ}
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ u₀) (j : J) :
    ∀ᶠ k in l, finPopMean (fun i ↦ x k i j ^ 4) ≤ u₀ :=
  hx4.mono fun k hk ↦ (show finPopMean (fun i ↦ x k i j ^ 4) ≤
      finPopMean (fun i ↦ ∑ m : J, x k i m ^ 4) by
    simp only [finPopMean_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact Finset.single_le_sum (f := fun m : J ↦ x k i m ^ 4)
      (fun m _ ↦ by positivity) (Finset.mem_univ j)).trans hk

private lemma tendsto_arm_sizes_of_ratio' {ι : Type*} {U : ι → Type*} [∀ k, Fintype (U k)]
    {n : ι → ℕ} {l : Filter ι} {e₁ : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁)) :
    Tendsto (fun k ↦ (n k : ℝ)) l atTop ∧
      Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ))
        l (𝓝 (1 - e₁)) ∧
      Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop := by
  have h1 : Tendsto (fun k ↦ (n k : ℝ)) l atTop :=
    (he₁.pos_mul_atTop he₁0 hN).congr' <|
      (hN.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hk ↦ div_mul_cancel₀ _ hk.ne'
  have h2 : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ) / (Fintype.card (U k) : ℝ))
      l (𝓝 (1 - e₁)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub he₁).congr fun k ↦ by
      have hb_ne : (Fintype.card (U k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hnN k; omega)
      rw [Nat.cast_sub (hnN k).le]; field_simp [hb_ne]
  have h3 : Tendsto (fun k ↦ ((Fintype.card (U k) - n k : ℕ) : ℝ)) l atTop :=
    (h2.pos_mul_atTop (sub_pos.mpr he₁1) hN).congr' <|
      (hN.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hk ↦ div_mul_cancel₀ _ hk.ne'
  exact ⟨h1, h2, h3⟩

private lemma continuous_dotProduct_prod {J : Type*} [Fintype J] :
    Continuous (fun p : (J → ℝ) × (J → ℝ) ↦ p.1 ⬝ᵥ p.2) :=
  continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)

private lemma continuous_mulVec_prod {J : Type*} [Fintype J] :
    Continuous (fun p : Matrix J J ℝ × (J → ℝ) ↦ p.1 *ᵥ p.2) :=
  continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun m _ ↦
    ((continuous_apply m).comp ((continuous_apply j).comp continuous_fst)).mul
      ((continuous_apply m).comp continuous_snd)

/-- Treated-arm empirical residual second-moment WLLN: for any consistent slope sequence
`γHat₁ →ₚ γ₁`, the treated-arm average squared linear residual converges in probability to
`limAdjustedVar S_xx S_xY1 S_Y11 γ₁`. -/
theorem tendstoInProb_subMean_sq_armLinResidual_treated {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {γHat₁ : (k : ι) → Finset (U k) → (J → ℝ)} {γ₁ : J → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY1 : J → ℝ} {S_Y11 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C)
    (hγ1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₁ l γ₁) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2))
      l (limAdjustedVar S_xx S_xY1 S_Y11 γ₁) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨hn_atTop, _, _⟩ := tendsto_arm_sizes_of_ratio' hnN hN he₁0 he₁1 he₁
  have hx4_j := eventually_finPopMean_coord_pow_four_le' hx4
  have hSxx_prob : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov S (x k) (x k)) l S_xx := by
    refine tendstoInProb_matrix_iff.mpr fun j m ↦ ?_
    simpa only [subVecCov_apply] using
      tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1 (fun k ↦ (hnN k).le)
        hN hn_atTop (by simpa only [finPopVecVar_apply, finPopVecCov_apply] using hS_xx j m)
        (hx4_j j) (hx4_j m)
  have hSxY1_prob : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S j ↦ subCov S (fun i ↦ x k i j) (observedOutcome S (Y₀ k) (Y₁ k))) l S_xY1 := by
    refine tendstoInProb_pi_iff.mpr fun j ↦ ?_
    simpa only [subCov_observedOutcome_treated'] using
      tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1 (fun k ↦ (hnN k).le)
        hN hn_atTop (hS_xY1 j) (hx4_j j) hY1_4
  have hSY11_prob : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subCov S (observedOutcome S (Y₀ k) (Y₁ k)) (observedOutcome S (Y₀ k) (Y₁ k)))
      l S_Y11 := by
    simpa only [subCov_observedOutcome_self_treated, finPopCov_self] using
      tendstoInProb_subCov_uniformSubsetMeasure_of_fourth_moment_bdd hn1 (fun k ↦ (hnN k).le)
        hN hn_atTop (by simpa only [finPopVar_apply] using hS_Y11) hY1_4 hY1_4
  have hcross : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ γHat₁ k S ⬝ᵥ
        fun j ↦ subCov S (fun i ↦ x k i j) (observedOutcome S (Y₀ k) (Y₁ k)))
      l (γ₁ ⬝ᵥ S_xY1) :=
    (hγ1.prodMk hSxY1_prob).continuous_comp continuous_dotProduct_prod.continuousAt
  have hmv : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov S (x k) (x k) *ᵥ γHat₁ k S) l (S_xx *ᵥ γ₁) :=
    (hSxx_prob.prodMk hγ1).continuous_comp continuous_mulVec_prod.continuousAt
  have hquad : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ γHat₁ k S ⬝ᵥ (subVecCov S (x k) (x k) *ᵥ γHat₁ k S))
      l (γ₁ ⬝ᵥ (S_xx *ᵥ γ₁)) :=
    (hγ1.prodMk hmv).continuous_comp continuous_dotProduct_prod.continuousAt
  have hlim := (hSY11_prob.sub ((tendstoInProb_const _ l (2 : ℝ)).mul hcross)).add hquad
  rw [← limAdjustedVar_apply S_xx S_xY1 S_Y11 γ₁] at hlim
  refine hlim.congr_ae (Eventually.of_forall fun k ↦ ?_)
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
  rw [subMean_sq_armLinResidual (Finset.card_pos.mp (by rw [hcard]; exact hn1 k))
    (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S), limAdjustedVar_apply]

/-- Control-arm empirical residual second-moment WLLN: for any consistent slope sequence
`γHat₀ →ₚ γ₀`, the control-arm average squared linear residual converges in probability to
`limAdjustedVar S_xx S_xY0 S_Y00 γ₀`. -/
theorem tendstoInProb_subMean_sq_armLinResidual_control {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {γHat₀ : (k : ι) → Finset (U k) → (J → ℝ)} {γ₀ : J → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 : J → ℝ} {S_Y00 C : ℝ}
    (_hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hγ0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₀ l γ₀) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2))
      l (limAdjustedVar S_xx S_xY0 S_Y00 γ₀) := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  obtain ⟨_, _, hNn_atTop⟩ := tendsto_arm_sizes_of_ratio' hnN hN he₁0 he₁1 he₁
  have hx4_j := eventually_finPopMean_coord_pow_four_le' hx4
  have hSxx_prob : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov Sᶜ (x k) (x k)) l S_xx := by
    refine tendstoInProb_matrix_iff.mpr fun j m ↦ ?_
    simpa only [subVecCov_apply] using
      tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
        (by simpa only [finPopVecVar_apply, finPopVecCov_apply] using hS_xx j m)
        (hx4_j j) (hx4_j m)
  have hSxY0_prob : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S j ↦ subCov Sᶜ (fun i ↦ x k i j) (observedOutcome S (Y₀ k) (Y₁ k))) l S_xY0 := by
    refine tendstoInProb_pi_iff.mpr fun j ↦ ?_
    simpa only [subCov_observedOutcome_control'] using
      tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
        (hS_xY0 j) (hx4_j j) hY0_4
  have hSY00_prob : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subCov Sᶜ (observedOutcome S (Y₀ k) (Y₁ k)) (observedOutcome S (Y₀ k) (Y₁ k)))
      l S_Y00 := by
    simpa only [subCov_observedOutcome_self_control, finPopCov_self] using
      tendstoInProb_subCov_compl_uniformSubsetMeasure_of_fourth_moment_bdd hnN hN hNn_atTop
        (by simpa only [finPopVar_apply] using hS_Y00) hY0_4 hY0_4
  have hcross : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ γHat₀ k S ⬝ᵥ
        fun j ↦ subCov Sᶜ (fun i ↦ x k i j) (observedOutcome S (Y₀ k) (Y₁ k)))
      l (γ₀ ⬝ᵥ S_xY0) :=
    (hγ0.prodMk hSxY0_prob).continuous_comp continuous_dotProduct_prod.continuousAt
  have hmv : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subVecCov Sᶜ (x k) (x k) *ᵥ γHat₀ k S) l (S_xx *ᵥ γ₀) :=
    (hSxx_prob.prodMk hγ0).continuous_comp continuous_mulVec_prod.continuousAt
  have hquad : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ γHat₀ k S ⬝ᵥ (subVecCov Sᶜ (x k) (x k) *ᵥ γHat₀ k S))
      l (γ₀ ⬝ᵥ (S_xx *ᵥ γ₀)) :=
    (hγ0.prodMk hmv).continuous_comp continuous_dotProduct_prod.continuousAt
  have hlim := (hSY00_prob.sub ((tendstoInProb_const _ l (2 : ℝ)).mul hcross)).add hquad
  rw [← limAdjustedVar_apply S_xx S_xY0 S_Y00 γ₀] at hlim
  refine hlim.congr_ae (Eventually.of_forall fun k ↦ ?_)
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
  have hSc : Sᶜ.Nonempty := by
    have hlt := hnN k
    rw [← Finset.card_pos, Finset.card_compl, hcard]
    omega
  rw [subMean_sq_armLinResidual hSc (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S),
    limAdjustedVar_apply]

private lemma armLinResidual_sq_mul_dotProduct_sq_le {U J : Type*} [Fintype J]
    (x : U → (J → ℝ)) (Y : U → ℝ) (mX γ v : J → ℝ) (mY : ℝ) (i : U) :
    ((Y i - mY) - (x i - mX) ⬝ᵥ γ) ^ 2 * ((x i - mX) ⬝ᵥ v) ^ 2 ≤
      ((Y i - mY) ^ 4 + ∑ j : J, (x i j - mX j) ^ 4) *
        ((∑ j : J, v j ^ 2) * (1 + (1 + 2 * ∑ j : J, γ j ^ 2) * (Fintype.card J : ℝ))) := by
  have hd_sq : ((x i - mX) ⬝ᵥ v) ^ 2 ≤
      (∑ j : J, v j ^ 2) * ∑ j : J, (x i j - mX j) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply]
    rw [show ∑ j : J, (x i j - mX j) * v j = ∑ j : J, v j * (x i j - mX j) from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v fun j ↦ x i j - mX j
  have he_sq : ((Y i - mY) - (x i - mX) ⬝ᵥ γ) ^ 2 ≤
      2 * (Y i - mY) ^ 2 + 2 * (∑ j : J, γ j ^ 2) * ∑ j : J, (x i j - mX j) ^ 2 := by
    have hcs : ((x i - mX) ⬝ᵥ γ) ^ 2 ≤
        (∑ j : J, γ j ^ 2) * ∑ j : J, (x i j - mX j) ^ 2 := by
      simp only [dotProduct, Pi.sub_apply]
      rw [show ∑ j : J, (x i j - mX j) * γ j = ∑ j : J, γ j * (x i j - mX j) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ γ fun j ↦ x i j - mX j
    have h2 : ((Y i - mY) - (x i - mX) ⬝ᵥ γ) ^ 2 ≤
        2 * (Y i - mY) ^ 2 + 2 * ((x i - mX) ⬝ᵥ γ) ^ 2 := by
      nlinarith [sq_nonneg ((Y i - mY) + (x i - mX) ⬝ᵥ γ)]
    nlinarith
  have hx4_cs : (∑ j : J, (x i j - mX j) ^ 2) ^ 2 ≤
      (Fintype.card J : ℝ) * ∑ j : J, (x i j - mX j) ^ 4 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j ↦ (x i j - mX j) ^ 2)
    simpa only [Finset.card_univ, show ∀ j : J, ((x i j - mX j) ^ 2) ^ 2 = (x i j - mX j) ^ 4
      from fun _ ↦ by ring] using hcs
  set sy : ℝ := (Y i - mY) ^ 2
  set sx2 : ℝ := ∑ j : J, (x i j - mX j) ^ 2
  set sx4 : ℝ := ∑ j : J, (x i j - mX j) ^ 4
  set ng : ℝ := ∑ j : J, γ j ^ 2
  set nv : ℝ := ∑ j : J, v j ^ 2
  have hsy_nn : 0 ≤ sy := sq_nonneg _
  have hsx2_nn : 0 ≤ sx2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsx4_nn : 0 ≤ sx4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hng_nn : 0 ≤ ng := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnv_nn : 0 ≤ nv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hamgm : 2 * sy * sx2 ≤ sy ^ 2 + sx2 ^ 2 := by nlinarith [sq_nonneg (sy - sx2)]
  have h1 : ((Y i - mY) - (x i - mX) ⬝ᵥ γ) ^ 2 * ((x i - mX) ⬝ᵥ v) ^ 2 ≤
      nv * (sy ^ 2 + (1 + 2 * ng) * sx2 ^ 2) := by
    calc ((Y i - mY) - (x i - mX) ⬝ᵥ γ) ^ 2 * ((x i - mX) ⬝ᵥ v) ^ 2
        ≤ (2 * sy + 2 * ng * sx2) * (nv * sx2) :=
            mul_le_mul he_sq hd_sq (sq_nonneg _) (by positivity)
      _ = nv * (2 * sy * sx2 + 2 * ng * sx2 ^ 2) := by ring
      _ ≤ nv * ((sy ^ 2 + sx2 ^ 2) + 2 * ng * sx2 ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hamgm le_rfl) hnv_nn
      _ = nv * (sy ^ 2 + (1 + 2 * ng) * sx2 ^ 2) := by ring
  have h2 : sy ^ 2 + (1 + 2 * ng) * sx2 ^ 2 ≤
      (sy ^ 2 + sx4) * (1 + (1 + 2 * ng) * (Fintype.card J : ℝ)) := by
    have hmul : (1 + 2 * ng) * sx2 ^ 2 ≤
        (1 + 2 * ng) * ((Fintype.card J : ℝ) * sx4) :=
      mul_le_mul_of_nonneg_left hx4_cs (by positivity)
    set K : ℝ := (1 + 2 * ng) * (Fintype.card J : ℝ)
    have hK_nn : 0 ≤ K := by positivity
    have hsy2_nn : 0 ≤ sy ^ 2 := sq_nonneg _
    nlinarith
  calc ((Y i - mY) - (x i - mX) ⬝ᵥ γ) ^ 2 * ((x i - mX) ⬝ᵥ v) ^ 2
      ≤ nv * (sy ^ 2 + (1 + 2 * ng) * sx2 ^ 2) := h1
    _ ≤ nv * ((sy ^ 2 + sx4) * (1 + (1 + 2 * ng) * (Fintype.card J : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hnv_nn
    _ = ((Y i - mY) ^ 4 + ∑ j : J, (x i j - mX j) ^ 4) *
          ((∑ j : J, v j ^ 2) * (1 + (1 + 2 * ∑ j : J, γ j ^ 2) * (Fintype.card J : ℝ))) := by
          dsimp only [sy, sx4, ng, nv]; ring

private lemma subMean_sq_armLinResidual_mul_dotProduct_sq_le {U J : Type*} [Fintype J]
    {T : Finset U} (hT : T.Nonempty) (x : U → (J → ℝ)) (Y : U → ℝ) (γ v : J → ℝ) :
    subMean T (fun i ↦ armLinResidual T x Y γ i ^ 2 * ((x i - subVecMean T x) ⬝ᵥ v) ^ 2) ≤
      (subMean T (fun i ↦ Y i ^ 4) + ∑ j : J, subMean T (fun i ↦ x i j ^ 4)) *
        (16 * (∑ j : J, v j ^ 2) *
          (1 + (1 + 2 * ∑ j : J, γ j ^ 2) * (Fintype.card J : ℝ))) := by
  set B : ℝ := (∑ j : J, v j ^ 2) * (1 + (1 + 2 * ∑ j : J, γ j ^ 2) * (Fintype.card J : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  have hsum_pt : ∑ i ∈ T, armLinResidual T x Y γ i ^ 2 * ((x i - subVecMean T x) ⬝ᵥ v) ^ 2 ≤
      (∑ i ∈ T, (Y i - subMean T Y) ^ 4 +
        ∑ j : J, ∑ i ∈ T, (x i j - subVecMean T x j) ^ 4) * B := by
    have hpt1 : ∑ i ∈ T, armLinResidual T x Y γ i ^ 2 * ((x i - subVecMean T x) ⬝ᵥ v) ^ 2 ≤
        ∑ i ∈ T, ((Y i - subMean T Y) ^ 4 + ∑ j : J, (x i j - subVecMean T x j) ^ 4) * B := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := armLinResidual_sq_mul_dotProduct_sq_le x Y (subVecMean T x)
        γ v (subMean T Y) i
      rw [← armLinResidual_apply] at hle
      exact hle
    have hsplit : ∑ i ∈ T, ((Y i - subMean T Y) ^ 4 + ∑ j : J, (x i j - subVecMean T x j) ^ 4) * B =
        (∑ i ∈ T, (Y i - subMean T Y) ^ 4 +
          ∑ j : J, ∑ i ∈ T, (x i j - subVecMean T x j) ^ 4) * B := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := Finset.univ)]
    exact hpt1.trans_eq hsplit
  have hpt : subMean T (fun i ↦ armLinResidual T x Y γ i ^ 2 *
        ((x i - subVecMean T x) ⬝ᵥ v) ^ 2) ≤
      (subMean T (fun i ↦ (Y i - subMean T Y) ^ 4) +
        ∑ j : J, subMean T (fun i ↦ (x i j - subVecMean T x j) ^ 4)) * B := by
    have hmul := mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr (Nat.cast_nonneg T.card))
    have hrhs : (T.card : ℝ)⁻¹ * ((∑ i ∈ T, (Y i - subMean T Y) ^ 4 +
          ∑ j : J, ∑ i ∈ T, (x i j - subVecMean T x j) ^ 4) * B) =
        (subMean T (fun i ↦ (Y i - subMean T Y) ^ 4) +
          ∑ j : J, subMean T (fun i ↦ (x i j - subVecMean T x j) ^ 4)) * B := by
      have h1 : (T.card : ℝ)⁻¹ * (∑ i ∈ T, (Y i - subMean T Y) ^ 4 +
            ∑ j : J, ∑ i ∈ T, (x i j - subVecMean T x j) ^ 4) =
          subMean T (fun i ↦ (Y i - subMean T Y) ^ 4) +
            ∑ j : J, subMean T (fun i ↦ (x i j - subVecMean T x j) ^ 4) := by
        rw [mul_add, Finset.mul_sum (s := Finset.univ)]
        simp only [subMean_apply]
      rw [← mul_assoc, mul_comm ((T.card : ℝ)⁻¹), mul_assoc, ← h1, ← mul_assoc,
        mul_comm ((T.card : ℝ)⁻¹), mul_assoc]
    rw [subMean_apply]
    exact hmul.trans_eq hrhs
  have hmom : subMean T (fun i ↦ (Y i - subMean T Y) ^ 4) +
        ∑ j : J, subMean T (fun i ↦ (x i j - subVecMean T x j) ^ 4) ≤
      16 * (subMean T (fun i ↦ Y i ^ 4) + ∑ j : J, subMean T (fun i ↦ x i j ^ 4)) := by
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (subMean_centered_pow_four_le hT Y)
      (Finset.sum_le_sum fun j _ ↦ ?_)
    simpa only [subVecMean_apply] using subMean_centered_pow_four_le hT (fun i ↦ x i j)
  exact hpt.trans ((mul_le_mul_of_nonneg_right hmom hB_nn).trans_eq (by dsimp only [B]; ring))

/-- Treated-arm quadratic leverage remainder WLLN: whenever `γHat₁ →ₚ γ₁` and `vHat₁ →ₚ 0`,
`subMean S (fun i ↦ armLinResidual S (x k) Y_obs (γHat₁ k S) i ^ 2 *
  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) →ₚ 0`. -/
theorem tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_treated
    {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {γHat₁ vHat₁ : (k : ι) → Finset (U k) → (J → ℝ)} {γ₁ : J → ℝ}
    {l : Filter ι} {C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k ≤ Fintype.card (U k))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C)
    (hγ1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₁ l γ₁)
    (hv1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) vHat₁ l 0) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2))
      l 0 := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k)
  let A : (k : ι) → Finset (U k) → ℝ := fun k S ↦
    subMean S (fun i ↦ Y₁ k i ^ 4) + ∑ j : J, subMean S (fun i ↦ x k i j ^ 4)
  let B : (k : ι) → Finset (U k) → ℝ := fun k S ↦
    16 * (∑ j : J, vHat₁ k S j ^ 2) *
      (1 + (1 + 2 * ∑ j : J, γHat₁ k S j ^ 2) * (Fintype.card J : ℝ))
  have hA_nonneg : ∀ k S, 0 ≤ A k S := fun k S ↦ by
    simp only [A, subMean_apply]
    exact add_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hB_nonneg : ∀ k S, 0 ≤ B k S := fun k S ↦ by dsimp only [B]; positivity
  have hA_bdd : ∀ᶠ k in l, ∫ S, A k S ∂(uniformSubsetMeasure (U k) (n k)) ≤
      (1 + (Fintype.card J : ℝ)) * max C 0 := by
    filter_upwards [hx4, hY1_4] with k hkx hky
    have hint : ∫ S, A k S ∂(uniformSubsetMeasure (U k) (n k)) =
        finPopMean (fun i ↦ Y₁ k i ^ 4) + ∑ j : J, finPopMean (fun i ↦ x k i j ^ 4) := by
      simp only [A]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_subMean_uniformSubsetMeasure (hn1 k) (hnN k) (fun i ↦ Y₁ k i ^ 4)]
      congr 1
      have hsum_int : ∀ s : Finset J,
          ∫ S, (∑ j ∈ s, subMean S (fun i ↦ x k i j ^ 4)) ∂(uniformSubsetMeasure (U k) (n k)) =
          ∑ j ∈ s, ∫ S, subMean S (fun i ↦ x k i j ^ 4) ∂(uniformSubsetMeasure (U k) (n k)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
      rw [hsum_int Finset.univ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact integral_subMean_uniformSubsetMeasure (hn1 k) (hnN k) (fun i ↦ x k i j ^ 4)
    have hxsum : ∑ j : J, finPopMean (fun i ↦ x k i j ^ 4) =
        finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) := by
      simp only [finPopMean_apply]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hint, hxsum]
    have hC_nn : 0 ≤ max C 0 := le_max_right C 0
    have h1 : finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ max C 0 := hky.trans (le_max_left C 0)
    have h2 : finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ max C 0 := hkx.trans (le_max_left C 0)
    by_cases hJ : Nonempty J
    · have hJ_ge : (1 : ℝ) ≤ (Fintype.card J : ℝ) := by
        have hpos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr hJ
        exact_mod_cast hpos
      have hm : 1 * max C 0 ≤ (Fintype.card J : ℝ) * max C 0 :=
        mul_le_mul_of_nonneg_right hJ_ge hC_nn
      nlinarith
    · have hEmpty : IsEmpty J := not_nonempty_iff.mp hJ
      have h2' : finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) = 0 := by
        simp [finPopMean_apply]
      have hcard0 : (Fintype.card J : ℝ) = 0 := by simp
      rw [h2', hcard0]
      linarith
  have hB_lim : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) B l 0 := by
    let gB : (J → ℝ) × (J → ℝ) → ℝ := fun p ↦
      16 * (∑ j : J, p.1 j ^ 2) * (1 + (1 + 2 * ∑ j : J, p.2 j ^ 2) * (Fintype.card J : ℝ))
    have hgB : Continuous gB := by
      refine (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_fst).pow 2)).mul
        (continuous_const.add ((continuous_const.add (continuous_const.mul
          (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_snd).pow 2))).mul
          continuous_const))
    simpa [B, gB] using (hv1.prodMk hγ1).continuous_comp hgB.continuousAt
  refine tendstoInProb_zero_of_abs_le_mul hA_nonneg hB_nonneg ?_
    (fun _ ↦ Integrable.of_finite) hA_bdd hB_lim
  intro k
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hn1 k)
  have hnn : 0 ≤ subMean S (fun i ↦
      armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
        ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) := by
    simp only [subMean_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [abs_of_nonneg hnn]
  have hcongr : subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) =
      subMean S (fun i ↦ armLinResidual S (x k) (Y₁ k) (γHat₁ k S) i ^ 2 *
        ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2) := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [armLinResidual_observedOutcome_mem S (x k) (Y₀ k) (Y₁ k) (γHat₁ k S) hi]
  rw [hcongr]
  exact subMean_sq_armLinResidual_mul_dotProduct_sq_le hS (x k) (Y₁ k) (γHat₁ k S) (vHat₁ k S)

/-- Control-arm quadratic leverage remainder WLLN: whenever `γHat₀ →ₚ γ₀` and `vHat₀ →ₚ 0`,
`subMean Sᶜ (fun i ↦ armLinResidual Sᶜ (x k) Y_obs (γHat₀ k S) i ^ 2 *
  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) →ₚ 0`. -/
theorem tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_control
    {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {γHat₀ vHat₀ : (k : ι) → Finset (U k) → (J → ℝ)} {γ₀ : J → ℝ}
    {l : Filter ι} {C : ℝ}
    (hnN : ∀ k, n k < Fintype.card (U k))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hγ0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₀ l γ₀)
    (hv0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) vHat₀ l 0) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
          ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2))
      l 0 := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  let A : (k : ι) → Finset (U k) → ℝ := fun k S ↦
    subMean Sᶜ (fun i ↦ Y₀ k i ^ 4) + ∑ j : J, subMean Sᶜ (fun i ↦ x k i j ^ 4)
  let B : (k : ι) → Finset (U k) → ℝ := fun k S ↦
    16 * (∑ j : J, vHat₀ k S j ^ 2) *
      (1 + (1 + 2 * ∑ j : J, γHat₀ k S j ^ 2) * (Fintype.card J : ℝ))
  have hA_nonneg : ∀ k S, 0 ≤ A k S := fun k S ↦ by
    simp only [A, subMean_apply]
    exact add_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hB_nonneg : ∀ k S, 0 ≤ B k S := fun k S ↦ by dsimp only [B]; positivity
  have hcompl_int : ∀ k (u : U k → ℝ),
      ∫ S, subMean Sᶜ u ∂(uniformSubsetMeasure (U k) (n k)) = finPopMean u := by
    intro k u
    have hint := integral_map (μ := uniformSubsetMeasure (U k) (n k))
      (φ := fun S : Finset (U k) ↦ Sᶜ) (f := fun T : Finset (U k) ↦ subMean T u)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [map_compl_uniformSubsetMeasure (hnN k).le] at hint
    rw [← hint]
    exact integral_subMean_uniformSubsetMeasure (by have := hnN k; omega) (Nat.sub_le _ _) u
  have hA_bdd : ∀ᶠ k in l, ∫ S, A k S ∂(uniformSubsetMeasure (U k) (n k)) ≤
      (1 + (Fintype.card J : ℝ)) * max C 0 := by
    filter_upwards [hx4, hY0_4] with k hkx hky
    have hint : ∫ S, A k S ∂(uniformSubsetMeasure (U k) (n k)) =
        finPopMean (fun i ↦ Y₀ k i ^ 4) + ∑ j : J, finPopMean (fun i ↦ x k i j ^ 4) := by
      simp only [A]
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        hcompl_int k (fun i ↦ Y₀ k i ^ 4)]
      congr 1
      have hsum_int : ∀ s : Finset J,
          ∫ S, (∑ j ∈ s, subMean Sᶜ (fun i ↦ x k i j ^ 4)) ∂(uniformSubsetMeasure (U k) (n k)) =
          ∑ j ∈ s, ∫ S, subMean Sᶜ (fun i ↦ x k i j ^ 4) ∂(uniformSubsetMeasure (U k) (n k)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
      rw [hsum_int Finset.univ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact hcompl_int k (fun i ↦ x k i j ^ 4)
    have hxsum : ∑ j : J, finPopMean (fun i ↦ x k i j ^ 4) =
        finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) := by
      simp only [finPopMean_apply]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hint, hxsum]
    have hC_nn : 0 ≤ max C 0 := le_max_right C 0
    have h1 : finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ max C 0 := hky.trans (le_max_left C 0)
    have h2 : finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ max C 0 := hkx.trans (le_max_left C 0)
    by_cases hJ : Nonempty J
    · have hJ_ge : (1 : ℝ) ≤ (Fintype.card J : ℝ) := by
        have hpos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr hJ
        exact_mod_cast hpos
      have hm : 1 * max C 0 ≤ (Fintype.card J : ℝ) * max C 0 :=
        mul_le_mul_of_nonneg_right hJ_ge hC_nn
      nlinarith
    · have hEmpty : IsEmpty J := not_nonempty_iff.mp hJ
      have h2' : finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) = 0 := by
        simp [finPopMean_apply]
      have hcard0 : (Fintype.card J : ℝ) = 0 := by simp
      rw [h2', hcard0]
      linarith
  have hB_lim : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) B l 0 := by
    let gB : (J → ℝ) × (J → ℝ) → ℝ := fun p ↦
      16 * (∑ j : J, p.1 j ^ 2) * (1 + (1 + 2 * ∑ j : J, p.2 j ^ 2) * (Fintype.card J : ℝ))
    have hgB : Continuous gB := by
      refine (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
        ((continuous_apply j).comp continuous_fst).pow 2)).mul
        (continuous_const.add ((continuous_const.add (continuous_const.mul
          (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_snd).pow 2))).mul
          continuous_const))
    simpa [B, gB] using (hv0.prodMk hγ0).continuous_comp hgB.continuousAt
  refine tendstoInProb_zero_of_abs_le_mul hA_nonneg hB_nonneg ?_
    (fun _ ↦ Integrable.of_finite) hA_bdd hB_lim
  intro k
  filter_upwards [ae_card_eq_uniformSubsetMeasure] with S hcard
  have hSc : Sᶜ.Nonempty := by
    have hlt := hnN k
    rw [← Finset.card_pos, Finset.card_compl, hcard]
    omega
  have hnn : 0 ≤ subMean Sᶜ (fun i ↦
      armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
        ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) := by
    simp only [subMean_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [abs_of_nonneg hnn]
  have hcongr : subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
          ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) =
      subMean Sᶜ (fun i ↦ armLinResidual Sᶜ (x k) (Y₀ k) (γHat₀ k S) i ^ 2 *
        ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2) := by
    simp only [subMean_apply]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [armLinResidual_observedOutcome_notMem S (x k) (Y₀ k) (Y₁ k) (γHat₀ k S) hi]
  rw [hcongr]
  exact subMean_sq_armLinResidual_mul_dotProduct_sq_le hSc (x k) (Y₀ k) (γHat₀ k S) (vHat₀ k S)

private lemma abs_subMean_sq_mul_le_sqrt {U : Type*} {T : Finset U} (_hT : T.Nonempty)
    (e d : U → ℝ) :
    |subMean T (fun i ↦ e i ^ 2 * d i)| ≤
      Real.sqrt (subMean T (fun i ↦ e i ^ 2) * subMean T (fun i ↦ e i ^ 2 * d i ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T e (fun i ↦ e i * d i)
  have heq : ∑ i ∈ T, e i ^ 2 * d i = ∑ i ∈ T, e i * (e i * d i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have heq2 : ∑ i ∈ T, (e i * d i) ^ 2 = ∑ i ∈ T, e i ^ 2 * d i ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : subMean T (fun i ↦ e i ^ 2 * d i) ^ 2 ≤
      subMean T (fun i ↦ e i ^ 2) * subMean T (fun i ↦ e i ^ 2 * d i ^ 2) := by
    simp only [subMean_apply]
    rw [heq, ← heq2]
    calc ((T.card : ℝ)⁻¹ * ∑ i ∈ T, e i * (e i * d i)) ^ 2
        = ((T.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ T, e i * (e i * d i)) ^ 2 := by ring
      _ ≤ ((T.card : ℝ) ^ 2)⁻¹ * ((∑ i ∈ T, e i ^ 2) * ∑ i ∈ T, (e i * d i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((T.card : ℝ)⁻¹ * ∑ i ∈ T, e i ^ 2) *
          ((T.card : ℝ)⁻¹ * ∑ i ∈ T, (e i * d i) ^ 2) := by ring
  exact Real.abs_le_sqrt hsq

/-- Treated-arm linear leverage cross-term WLLN: whenever `γHat₁ →ₚ γ₁` and `vHat₁ →ₚ 0`,
`subMean S (fun i ↦ armLinResidual S (x k) Y_obs (γHat₁ k S) i ^ 2 *
  ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)) →ₚ 0`. -/
theorem tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_treated
    {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {γHat₁ vHat₁ : (k : ι) → Finset (U k) → (J → ℝ)} {γ₁ : J → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY1 : J → ℝ} {S_Y11 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY1 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₁ k)) l (𝓝 (S_xY1 j)))
    (hS_Y11 : Tendsto (fun k ↦ finPopVar (Y₁ k)) l (𝓝 S_Y11))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY1_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₁ k i ^ 4) ≤ C)
    (hγ1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₁ l γ₁)
    (hv1 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) vHat₁ l 0) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean S (fun i ↦
        armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
          ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S)))
      l 0 := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have h1 := tendstoInProb_subMean_sq_armLinResidual_treated hn1 hnN hN he₁0 he₁1 he₁
    hS_xx hS_xY1 hS_Y11 hx4 hY1_4 hγ1 (Y₀ := Y₀)
  have h2 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_treated hn1
    (fun k ↦ (hnN k).le) hx4 hY1_4 hγ1 hv1 (Y₀ := Y₀)
  have hprod : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ Real.sqrt (
        subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2) *
        subMean S (fun i ↦
          armLinResidual S (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₁ k S) i ^ 2 *
            ((x k i - subVecMean S (x k)) ⬝ᵥ vHat₁ k S) ^ 2))) l 0 := by
    simpa [mul_zero, Real.sqrt_zero] using (h1.mul h2).continuous_comp continuous_sqrt.continuousAt
  refine tendstoInProb_iff.mpr fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (tendstoInProb_iff.mp hprod ε hε)
  refine measureReal_mono ?_
  intro S hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hω ⊢
  refine (abs_subMean_sq_mul_le_sqrt ?_ _ _).trans' hω
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp only [h, subMean_apply, Finset.card_empty, CharP.cast_eq_zero, _root_.inv_zero,
    Finset.sum_empty, mul_zero, abs_zero] at hω
  exact hε.not_ge hω

/-- Control-arm linear leverage cross-term WLLN: whenever `γHat₀ →ₚ γ₀` and `vHat₀ →ₚ 0`,
`subMean Sᶜ (fun i ↦ armLinResidual Sᶜ (x k) Y_obs (γHat₀ k S) i ^ 2 *
  ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)) →ₚ 0`. -/
theorem tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_control
    {ι J : Type*} [Fintype J]
    {U : ι → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] {n : ι → ℕ}
    {x : (k : ι) → U k → (J → ℝ)} {Y₀ Y₁ : (k : ι) → U k → ℝ}
    {γHat₀ vHat₀ : (k : ι) → Finset (U k) → (J → ℝ)} {γ₀ : J → ℝ}
    {l : Filter ι} {e₁ : ℝ} {S_xx : Matrix J J ℝ} {S_xY0 : J → ℝ} {S_Y00 C : ℝ}
    (hn1 : ∀ k, 1 ≤ n k) (hnN : ∀ k, n k < Fintype.card (U k))
    (hN : Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) l atTop)
    (he₁0 : 0 < e₁) (he₁1 : e₁ < 1)
    (he₁ : Tendsto (fun k ↦ (n k : ℝ) / (Fintype.card (U k) : ℝ)) l (𝓝 e₁))
    (hS_xx : ∀ j m, Tendsto (fun k ↦ finPopVecVar (x k) j m) l (𝓝 (S_xx j m)))
    (hS_xY0 : ∀ j, Tendsto (fun k ↦ finPopCov (fun i ↦ x k i j) (Y₀ k)) l (𝓝 (S_xY0 j)))
    (hS_Y00 : Tendsto (fun k ↦ finPopVar (Y₀ k)) l (𝓝 S_Y00))
    (hx4 : ∀ᶠ k in l, finPopMean (fun i ↦ ∑ j : J, x k i j ^ 4) ≤ C)
    (hY0_4 : ∀ᶠ k in l, finPopMean (fun i ↦ Y₀ k i ^ 4) ≤ C)
    (hγ0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) γHat₀ l γ₀)
    (hv0 : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k)) vHat₀ l 0) :
    tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ subMean Sᶜ (fun i ↦
        armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
          ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S)))
      l 0 := by
  let _ := fun k ↦ isProbabilityMeasure_uniformSubsetMeasure (hnN k).le
  have h1 := tendstoInProb_subMean_sq_armLinResidual_control hn1 hnN hN he₁0 he₁1 he₁
    hS_xx hS_xY0 hS_Y00 hx4 hY0_4 hγ0 (Y₁ := Y₁)
  have h2 := tendstoInProb_subMean_sq_armLinResidual_mul_dotProduct_sq_control hnN
    hx4 hY0_4 hγ0 hv0 (Y₁ := Y₁)
  have hprod : tendstoInProb (fun k ↦ uniformSubsetMeasure (U k) (n k))
      (fun k S ↦ Real.sqrt (
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2) *
        subMean Sᶜ (fun i ↦
          armLinResidual Sᶜ (x k) (observedOutcome S (Y₀ k) (Y₁ k)) (γHat₀ k S) i ^ 2 *
            ((x k i - subVecMean Sᶜ (x k)) ⬝ᵥ vHat₀ k S) ^ 2))) l 0 := by
    simpa [mul_zero, Real.sqrt_zero] using (h1.mul h2).continuous_comp continuous_sqrt.continuousAt
  refine tendstoInProb_iff.mpr fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (tendstoInProb_iff.mp hprod ε hε)
  refine measureReal_mono ?_
  intro S hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hω ⊢
  refine (abs_subMean_sq_mul_le_sqrt ?_ _ _).trans' hω
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp only [h, subMean_apply, Finset.card_empty, CharP.cast_eq_zero, _root_.inv_zero,
    Finset.sum_empty, mul_zero, abs_zero] at hω
  exact hε.not_ge hω

end ResidualWeakLaws

end ProbabilityTheory
