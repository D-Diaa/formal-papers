module

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.GenericChaining.BoundedAdditiveBernstein

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration

/-!
# Sub-Gaussian Matrix Deviation and Sample Covariance Quadratic-Form Supremum

This module proves Vershynin's sub-Gaussian matrix deviation inequality and Pilanci–Wainwright's
sample covariance quadratic-form supremum bound for mutually independent isotropic
`σ`-sub-Gaussian random vectors on `Fin d → ℝ`, entirely from first principles via Talagrand's
additive bounded-set generic chaining (`BoundedAdditiveBernstein`) and Majorizing Measures
(`MajorizingMeasure`).

## Main declarations

- `ProbabilityTheory.gaussianAbsWidth` (with `_def`, `_empty`, `_nonneg`, `_mono`,
  `_finset_le_sqrt_log`, `gammaFunctional_two_le_gaussianAbsWidth`):
  the absolute Gaussian width `W(Y) = 𝔼_{g ~ N(0, I_d)}[sup_{η ∈ Y} |⟨g, η⟩|]` on `Fin d → ℝ`.
- `ProbabilityTheory.empCovSqrtNorm`, `ProbabilityTheory.empCovQuadDev` (with `_def`, `_nonneg`,
  `empCovQuadDev_eq_sq_sub`, `abs_empCovQuadDev_le_of_abs_empCovSqrtNorm_sub_one_le`,
  `continuous_empCovSqrtNorm`, `continuous_empCovQuadDev`):
  empirical normalized Euclidean norm and quadratic-form covariance deviation processes.
- `ProbabilityTheory.hasTwoSidedSubGammaMGF_mul_sub_integral_of_hasSubgaussianMGF`:
  polarization sub-gamma MGF bound `(1024 * K₁^2 * K₂^2, 8 * K₁ * K₂)` for `U * V - ∫ U * V`.
- `ProbabilityTheory.one_le_sigma_of_isotropic`:
  isotropy lower bound `1 ≤ σ` for an isotropic `σ`-sub-Gaussian vector when `1 ≤ d` and `1 ≤ n`.
- `ProbabilityTheory.measureReal_abs_empCovSqrtNorm_sub_one_ge_le`:
  all-regime sub-Gaussian Euclidean norm concentration for a single unit direction `η`.
- `ProbabilityTheory.hasBernsteinIncrements_empCovSqrtNorm`:
  purely sub-Gaussian increments (`d₁ = 0`, `d₂ x y = (257 * σ^2 / √n) * euclideanDist d x y`) of
  `empCovSqrtNorm` on the unit sphere `{η : Fin d → ℝ | euclideanDist d η 0 = 1}`.
- `ProbabilityTheory.subgaussian_empCovSqrtNorm_sup_tail_lt`:
  **Vershynin's sub-Gaussian matrix deviation inequality** on arbitrary nonempty subsets of the
  Euclidean unit sphere.
- `ProbabilityTheory.subgaussian_empCovQuadDev_sup_tail_lt`,
  `ProbabilityTheory.pilanci_wainwright_quadDev_sup_le`,
  `ProbabilityTheory.pilanci_wainwright_quadDev_sup_le_of_le_sq`:
  **Pilanci–Wainwright quadratic-form sample covariance deviation inequalities** (general all-`u`,
  `δ ∈ (0, 1]`, and `δ ∈ (0, σ^2]` regimes).
- `ProbabilityTheory.exists_subgaussian_cov_witness`:
  positive non-vacuity witness on `Fin 2 → ℝ` with standard Gaussian vectors.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Absolute Gaussian Width on `Fin d → ℝ` -/

section GaussianAbsWidth

/-- The absolute Gaussian width of a subset `Y ⊆ Fin d → ℝ`, defined by
`W(Y) = 𝔼_{g ~ N(0, I_d)}[sup_{η ∈ Y} |∑ j, g j * η j|]` (with `sSup ∅ = 0`). -/
noncomputable def gaussianAbsWidth (d : ℕ) (Y : Set (Fin d → ℝ)) : ℝ :=
  ∫ g : Fin d → ℝ, sSup ((fun η : Fin d → ℝ ↦ |∑ j : Fin d, g j * η j|) '' Y)
    ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)

/-- Definitional unfolding of `gaussianAbsWidth`. -/
theorem gaussianAbsWidth_def (d : ℕ) (Y : Set (Fin d → ℝ)) :
    gaussianAbsWidth d Y =
      ∫ g : Fin d → ℝ, sSup ((fun η : Fin d → ℝ ↦ |∑ j : Fin d, g j * η j|) '' Y)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by rfl

@[simp]
theorem gaussianAbsWidth_empty (d : ℕ) : gaussianAbsWidth d ∅ = 0 := by
  simp [gaussianAbsWidth_def]

private lemma bddAbove_abs_dot_image {d : ℕ} {Y : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded Y) (g : Fin d → ℝ) :
    BddAbove ((fun η : Fin d → ℝ ↦ |∑ j : Fin d, g j * η j|) '' Y) := by
  obtain ⟨R, hYR⟩ := hbdd.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨R * ∑ j : Fin d, |g j|, ?_⟩
  rintro _ ⟨η, hη, rfl⟩
  have hηn : ‖η‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hYR hη
  calc |∑ j : Fin d, g j * η j|
      ≤ ∑ j : Fin d, |g j * η j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |g j| * |η j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin d, |g j| * R := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ((norm_le_pi_norm η j).trans hηn) (abs_nonneg _)
    _ = R * ∑ j : Fin d, |g j| := by rw [← Finset.sum_mul, mul_comm]

private lemma bddAbove_dot_image {d : ℕ} {Y : Set (Fin d → ℝ)}
    (hbdd : Bornology.IsBounded Y) (g : Fin d → ℝ) :
    BddAbove ((fun η : Fin d → ℝ ↦ ∑ j : Fin d, g j * η j) '' Y) := by
  obtain ⟨M, hM⟩ := bddAbove_abs_dot_image hbdd g
  exact ⟨M, by rintro _ ⟨η, hη, rfl⟩; exact (le_abs_self _).trans (hM ⟨η, hη, rfl⟩)⟩

private lemma integrable_sSup_abs_std_gaussian {d : ℕ} {Y : Set (Fin d → ℝ)}
    (hY : Y.Nonempty) (hbdd : Bornology.IsBounded Y) :
    Integrable (fun g : Fin d → ℝ ↦ sSup ((fun η : Fin d → ℝ ↦ |∑ j : Fin d, g j * η j|) '' Y))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  simpa using integrable_sSup_abs_weighted_gaussian (fun _ : Fin d ↦ (1 : ℝ)) hY hbdd

private lemma integrable_sSup_std_gaussian {d : ℕ} {Y : Set (Fin d → ℝ)}
    (hY : Y.Nonempty) (hbdd : Bornology.IsBounded Y) :
    Integrable (fun g : Fin d → ℝ ↦ sSup ((fun η : Fin d → ℝ ↦ ∑ j : Fin d, g j * η j) '' Y))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  simpa using integrable_sSup_weighted_gaussian (fun _ : Fin d ↦ (1 : ℝ)) hY hbdd

/-- Nonnegativity of `gaussianAbsWidth` for every subset `Y ⊆ Fin d → ℝ`. -/
theorem gaussianAbsWidth_nonneg (d : ℕ) (Y : Set (Fin d → ℝ)) :
    0 ≤ gaussianAbsWidth d Y := by
  rw [gaussianAbsWidth_def]
  exact integral_nonneg fun g ↦
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

/-- Monotonicity of `gaussianAbsWidth` under inclusion of bounded subsets. -/
theorem gaussianAbsWidth_mono {d : ℕ} {Y₁ Y₂ : Set (Fin d → ℝ)}
    (hsub : Y₁ ⊆ Y₂) (hbdd₂ : Bornology.IsBounded Y₂) :
    gaussianAbsWidth d Y₁ ≤ gaussianAbsWidth d Y₂ := by
  rcases Y₁.eq_empty_or_nonempty with rfl | hY₁
  · simp [gaussianAbsWidth_nonneg]
  · have hbdd₁ : Bornology.IsBounded Y₁ := hbdd₂.subset hsub
    have hY₂ : Y₂.Nonempty := hY₁.mono hsub
    exact integral_mono (integrable_sSup_abs_std_gaussian hY₁ hbdd₁)
      (integrable_sSup_abs_std_gaussian hY₂ hbdd₂) fun g ↦
      csSup_le_csSup (bddAbove_abs_dot_image hbdd₂ g) (hY₁.image _) (Set.image_mono hsub)

/-- Majorizing Measures lower bound in terms of `gaussianAbsWidth`:
for any nonempty bounded `Y ⊆ Fin d → ℝ`,
`γ_2(Y, euclideanDist d) ≤ 200000000 * gaussianAbsWidth d Y`. -/
theorem gammaFunctional_two_le_gaussianAbsWidth {d : ℕ} {Y : Set (Fin d → ℝ)}
    (hY : Y.Nonempty) (hbdd : Bornology.IsBounded Y) :
    gammaFunctional 2 Y (euclideanDist d) ≤ (200000000 : ℝ) * gaussianAbsWidth d Y := by
  have h1 : gammaFunctional 2 Y (euclideanDist d) ≤
      (200000000 : ℝ) *
        ∫ g : Fin d → ℝ, sSup ((fun η : Fin d → ℝ ↦ ∑ j : Fin d, g j * η j) '' Y)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    have hmm := gammaFunctional_two_le_integral_sSup_weighted (μ := fun _ : Fin d ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) hY hbdd
    have hdist : weightedEuclideanDist (fun _ : Fin d ↦ (1 : ℝ)) = euclideanDist d := by
      ext x y; exact weightedEuclideanDist_one x y
    simpa [hdist] using hmm
  have h2 :
      ∫ g : Fin d → ℝ, sSup ((fun η : Fin d → ℝ ↦ ∑ j : Fin d, g j * η j) '' Y)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) ≤
        gaussianAbsWidth d Y := by
    rw [gaussianAbsWidth_def]
    refine integral_mono (integrable_sSup_std_gaussian hY hbdd)
      (integrable_sSup_abs_std_gaussian hY hbdd) fun g ↦
      csSup_le (hY.image _) ?_
    rintro _ ⟨η, hη, rfl⟩
    exact (le_abs_self _).trans (le_csSup (bddAbove_abs_dot_image hbdd g) ⟨η, hη, rfl⟩)
  linarith

private lemma hasSubgaussianMGF_std_gaussian_dot {d : ℕ} (η : Fin d → ℝ) :
    HasSubgaussianMGF (fun g : Fin d → ℝ ↦ ∑ j : Fin d, g j * η j)
      ⟨∑ j : Fin d, η j ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hcoord : ∀ j : Fin d, HasSubgaussianMGF (fun g : Fin d → ℝ ↦ g j) 1 γ := fun j ↦ by
    have hid : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
      ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by rw [mgf_id_gaussianReal]; simp⟩
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j
    rwa [← HasSubgaussianMGF.id_map_iff (measurable_pi_apply j).aemeasurable, hmp.map_eq]
  have hind : iIndepFun (fun j (g : Fin d → ℝ) ↦ η j * g j) γ :=
    iIndepFun_pi fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
  let c : Fin d → ℝ≥0 := fun j ↦ ⟨η j ^ 2, sq_nonneg _⟩
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind
    (fun j (_ : j ∈ Finset.univ) ↦ (hcoord j).const_mul (η j))
  have hcongr : (fun g : Fin d → ℝ ↦ ∑ j : Fin d, η j * g j) =
      (fun g : Fin d → ℝ ↦ ∑ j : Fin d, g j * η j) := by
    ext g; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc : (∑ j : Fin d, c j * 1) =
      ⟨∑ j : Fin d, η j ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ := by
    apply NNReal.eq; rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_one]; rfl
  rwa [hcongr, hc] at hsum

/-- **Finite-set absolute Gaussian width bound**: if `F : Finset (Fin d → ℝ)` is nonempty and every
`η ∈ F` has `euclideanDist d η 0 ≤ R` (`0 ≤ R`), then
`gaussianAbsWidth d (F : Set (Fin d → ℝ)) ≤ R * √(2 * log (2 * F.card))`. -/
theorem gaussianAbsWidth_finset_le_sqrt_log {d : ℕ} {F : Finset (Fin d → ℝ)} (hF : F.Nonempty)
    {R : ℝ} (hR : 0 ≤ R) (hFR : ∀ η ∈ F, euclideanDist d η 0 ≤ R) :
    gaussianAbsWidth d (F : Set (Fin d → ℝ)) ≤ R * Real.sqrt (2 * Real.log (2 * F.card)) := by
  let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hsup_eq (g : Fin d → ℝ) :
      sSup ((fun η : Fin d → ℝ ↦ |∑ j : Fin d, g j * η j|) '' (F : Set (Fin d → ℝ))) =
        F.sup' hF (fun η ↦ |∑ j : Fin d, g j * η j|) := by
    apply le_antisymm
    · refine csSup_le ((Finset.coe_nonempty.mpr hF).image _) ?_
      rintro _ ⟨η, hη, rfl⟩; exact Finset.le_sup' (fun t : Fin d → ℝ ↦ |∑ j, g j * t j|) hη
    · refine Finset.sup'_le hF _ fun η hη ↦ ?_
      exact le_csSup (bddAbove_abs_dot_image F.finite_toSet.isBounded g) ⟨η, hη, rfl⟩
  rw [gaussianAbsWidth_def]; simp_rw [hsup_eq]
  have hsg : ∀ η ∈ F, HasSubgaussianMGF (fun g : Fin d → ℝ ↦ ∑ j : Fin d, g j * η j)
      ⟨R ^ 2, sq_nonneg R⟩ γ := fun η hη ↦ by
    refine (hasSubgaussianMGF_std_gaussian_dot η).mono ?_
    change ∑ j : Fin d, η j ^ 2 ≤ R ^ 2
    have hsq : ∑ j : Fin d, η j ^ 2 = euclideanDist d η 0 ^ 2 := by
      rw [euclideanDist_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hsq]; exact pow_le_pow_left₀ (euclideanDist_nonneg d η 0) (hFR η hη) 2
  refine (integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF hF hsg).trans_eq ?_
  have hcard : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hlog_nn : 0 ≤ Real.log (2 * (F.card : ℝ)) := Real.log_nonneg (by linarith)
  change Real.sqrt (2 * R ^ 2 * Real.log (2 * (F.card : ℝ))) =
    R * Real.sqrt (2 * Real.log (2 * (F.card : ℝ)))
  rw [show 2 * R ^ 2 * Real.log (2 * (F.card : ℝ)) =
      R ^ 2 * (2 * Real.log (2 * (F.card : ℝ))) by ring,
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]

end GaussianAbsWidth

/-! ### 2. Empirical Covariance Norm and Quadratic-Form Deviation -/

section EmpCovDefs

/-- The empirical normalized Euclidean norm `√((1 / n) * ∑ i, ⟨η, Z_i(ω)⟩^2)` of the sample
projection of `η : Fin d → ℝ` along `Z : Fin n → Ω → Fin d → ℝ`. -/
noncomputable def empCovSqrtNorm {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) (η : Fin d → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct η (Z i ω)) ^ 2)

/-- Definitional unfolding of `empCovSqrtNorm`. -/
theorem empCovSqrtNorm_def {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) (η : Fin d → ℝ) (ω : Ω) :
    empCovSqrtNorm Z η ω = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct η (Z i ω)) ^ 2) := by
  rfl

/-- Nonnegativity of `empCovSqrtNorm`. -/
theorem empCovSqrtNorm_nonneg {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) (η : Fin d → ℝ) (ω : Ω) :
    0 ≤ empCovSqrtNorm Z η ω := Real.sqrt_nonneg _

/-- The empirical sample covariance quadratic-form deviation
`(1 / n) * ∑ i, ⟨η, Z_i(ω)⟩^2 - ∑ j, η_j^2`. -/
noncomputable def empCovQuadDev {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) (η : Fin d → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, (dotProduct η (Z i ω)) ^ 2) - ∑ j : Fin d, η j ^ 2

/-- Definitional unfolding of `empCovQuadDev`. -/
theorem empCovQuadDev_def {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) (η : Fin d → ℝ) (ω : Ω) :
    empCovQuadDev Z η ω =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (dotProduct η (Z i ω)) ^ 2) - ∑ j : Fin d, η j ^ 2 := by
  rfl

/-- Sample-path continuity of `η ↦ empCovSqrtNorm Z η ω`. -/
theorem continuous_empCovSqrtNorm {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) (ω : Ω) :
    Continuous (fun η : Fin d → ℝ ↦ empCovSqrtNorm Z η ω) := by
  unfold empCovSqrtNorm dotProduct
  fun_prop

/-- Sample-path continuity of `η ↦ empCovQuadDev Z η ω`. -/
theorem continuous_empCovQuadDev {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) (ω : Ω) :
    Continuous (fun η : Fin d → ℝ ↦ empCovQuadDev Z η ω) := by
  unfold empCovQuadDev dotProduct
  fun_prop

private lemma sum_sq_eq_euclideanDist_zero_sq {d : ℕ} (η : Fin d → ℝ) :
    ∑ j : Fin d, η j ^ 2 = euclideanDist d η 0 ^ 2 := by
  rw [euclideanDist_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- On the Euclidean unit sphere `euclideanDist d η 0 = 1`, the quadratic deviation equals
`empCovSqrtNorm Z η ω ^ 2 - 1`. -/
theorem empCovQuadDev_eq_sq_sub {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) {η : Fin d → ℝ} (hη : euclideanDist d η 0 = 1) (ω : Ω) :
    empCovQuadDev Z η ω = empCovSqrtNorm Z η ω ^ 2 - 1 := by
  have hη_sq : ∑ j : Fin d, η j ^ 2 = 1 := by
    rw [sum_sq_eq_euclideanDist_zero_sq, hη, one_pow]
  rw [empCovQuadDev_def, empCovSqrtNorm_def,
    Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), hη_sq]

/-- Algebraic transfer from `|empCovSqrtNorm Z η ω - 1| ≤ r` to
`|empCovQuadDev Z η ω| ≤ 2 * r + r ^ 2` on the unit sphere. -/
theorem abs_empCovQuadDev_le_of_abs_empCovSqrtNorm_sub_one_le {Ω : Type*} {n d : ℕ}
    (Z : Fin n → Ω → Fin d → ℝ) {η : Fin d → ℝ} (hη : euclideanDist d η 0 = 1) (ω : Ω)
    {r : ℝ} (hr : |empCovSqrtNorm Z η ω - 1| ≤ r) :
    |empCovQuadDev Z η ω| ≤ 2 * r + r ^ 2 := by
  rw [empCovQuadDev_eq_sq_sub Z hη ω]
  set a : ℝ := empCovSqrtNorm Z η ω
  have ha_nn : 0 ≤ a := empCovSqrtNorm_nonneg Z η ω
  have hr_nn : 0 ≤ r := (abs_nonneg _).trans hr
  have hfac : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + 1)]
  have ha_le : a + 1 ≤ 2 + r := by linarith [(abs_le.mp hr).2]
  nlinarith [abs_nonneg (a - 1)]

end EmpCovDefs

/-! ### 3. Sub-Gamma MGF Bound for Products of Sub-Gaussian Random Variables -/

section SubgaussianProduct

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasTwoSidedSubGammaMGF_add_dependent_cov {Y Z : Ω → ℝ} {v₁ v₂ c : ℝ≥0}
    (hY : HasTwoSidedSubGammaMGF Y v₁ c P) (hZ : HasTwoSidedSubGammaMGF Z v₂ c P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ Y ω + Z ω) (2 * (v₁ + v₂)) (2 * c) P := by
  rw [hasTwoSidedSubGammaMGF_iff_abs]
  have h2t {t : ℝ} (ht : ((2 * c : ℝ≥0) : ℝ) * |t| < 1) : (c : ℝ) * |2 * t| < 1 := by
    rw [abs_mul, abs_of_pos two_pos]; push_cast at ht; linarith
  have hmem (W : Ω → ℝ) (v : ℝ≥0) (hW : HasTwoSidedSubGammaMGF W v c P) {t : ℝ}
      (hct : ((2 * c : ℝ≥0) : ℝ) * |t| < 1) : MemLp (fun ω ↦ Real.exp (t * W ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hW.right.aemeasurable.const_mul t).exp.aestronglyMeasurable)]
    simpa [← Real.exp_nat_mul, mul_assoc] using hW.integrable_exp_mul (h2t hct)
  refine ⟨fun t hct ↦ by
      have hmul : Integrable (fun ω ↦ Real.exp (t * Y ω) * Real.exp (t * Z ω)) P :=
        (hmem Y v₁ hY hct).integrable_mul (hmem Z v₂ hZ hct)
      simpa only [mul_add, Real.exp_add] using hmul, fun t hct ↦ ?_⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (by simpa using hmem Y v₁ hY hct) (by simpa using hmem Z v₂ hZ hct)
  simp_rw [show ∀ (W : Ω → ℝ) (ω : Ω), Real.exp (t * W ω) ^ (2 : ℝ) = Real.exp (2 * t * W ω)
    from fun W ω ↦ by rw [← Real.exp_mul]; congr 1; ring] at hcs
  have hden : (0 : ℝ) < 1 - ((2 * c : ℝ≥0) : ℝ) * |t| := sub_pos.mpr hct
  refine (show mgf (fun ω ↦ Y ω + Z ω) P t ≤ mgf Y P (2 * t) ^ (1 / 2 : ℝ) *
      mgf Z P (2 * t) ^ (1 / 2 : ℝ) by simpa only [mgf, mul_add, Real.exp_add] using hcs).trans
    ((mul_le_mul (Real.rpow_le_rpow mgf_nonneg (hY.mgf_le (h2t hct)) (by positivity))
      (Real.rpow_le_rpow mgf_nonneg (hZ.mgf_le (h2t hct)) (by positivity))
      (Real.rpow_nonneg mgf_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _)).trans_eq ?_)
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    show (c : ℝ) * |2 * t| = ((2 * c : ℝ≥0) : ℝ) * |t| by
      rw [abs_mul, abs_of_pos two_pos]; push_cast; ring]
  congr 1; push_cast at hden ⊢; field_simp [hden.ne']

private lemma hasSubgaussianMGF_half_add_dependent {U V : Ω → ℝ}
    (hU : HasSubgaussianMGF U 1 P) (hV : HasSubgaussianMGF V 1 P) :
    HasSubgaussianMGF (fun ω ↦ (U ω + V ω) / 2) 1 P := by
  have hmem (W : Ω → ℝ) (hW : HasSubgaussianMGF W 1 P) (t : ℝ) :
      MemLp (fun ω ↦ Real.exp ((t / 2) * W ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hW.aemeasurable.const_mul (t / 2)).exp.aestronglyMeasurable)]
    have h2 : (fun ω ↦ Real.exp (t / 2 * W ω) ^ 2) = fun ω ↦ Real.exp (t * W ω) := by
      ext ω; rw [← Real.exp_nat_mul]; congr 1; ring
    simpa [h2] using hW.integrable_exp_mul t
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmul : Integrable (fun ω ↦ Real.exp ((t / 2) * U ω) * Real.exp ((t / 2) * V ω)) P :=
      (hmem U hU t).integrable_mul (hmem V hV t)
    have heq : (fun ω ↦ Real.exp (t * ((U ω + V ω) / 2))) =
        fun ω ↦ Real.exp ((t / 2) * U ω) * Real.exp ((t / 2) * V ω) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    rwa [heq]
  · have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (by simpa using hmem U hU t) (by simpa using hmem V hV t)
    simp_rw [show ∀ (W : Ω → ℝ) (ω : Ω), Real.exp ((t / 2) * W ω) ^ (2 : ℝ) = Real.exp (t * W ω)
      from fun W ω ↦ by rw [← Real.exp_mul]; congr 1; ring] at hcs
    have hmgf_eq : mgf (fun ω ↦ (U ω + V ω) / 2) P t =
        ∫ ω, Real.exp ((t / 2) * U ω) * Real.exp ((t / 2) * V ω) ∂P := by
      rw [mgf]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    rw [hmgf_eq]
    refine hcs.trans <| (mul_le_mul
      (Real.rpow_le_rpow mgf_nonneg (hU.mgf_le t) (by positivity))
      (Real.rpow_le_rpow mgf_nonneg (hV.mgf_le t) (by positivity))
      (Real.rpow_nonneg mgf_nonneg _) (Real.rpow_nonneg (Real.exp_nonneg _) _)).trans_eq ?_
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1; push_cast; ring

/-- **Sub-gamma MGF bound for the centered product of two sub-Gaussian variables**: if `U` has
variance proxy `K₁ ^ 2` and `V` has variance proxy `K₂ ^ 2` under a probability measure `P`, then
`U * V - ∫ U * V` satisfies `HasTwoSidedSubGammaMGF` with parameters
`(1024 * K₁ ^ 2 * K₂ ^ 2, 8 * K₁ * K₂)`. -/
theorem hasTwoSidedSubGammaMGF_mul_sub_integral_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    {U V : Ω → ℝ} {K₁ K₂ : ℝ≥0} (hU : HasSubgaussianMGF U (K₁ ^ 2) P)
    (hV : HasSubgaussianMGF V (K₂ ^ 2) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ U ω * V ω - ∫ ω', U ω' * V ω' ∂P)
      (1024 * K₁ ^ 2 * K₂ ^ 2) (8 * K₁ * K₂) P := by
  rcases eq_or_ne K₁ 0 with rfl | hK₁
  · have hU0 : U =ᵐ[P] 0 :=
      (by simpa using hU : HasSubgaussianMGF U 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hUV0 : (fun ω ↦ U ω * V ω) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hU0.mono fun _ hω ↦ by simp [hω]
    simpa [integral_congr_ae hUV0] using HasTwoSidedSubGammaMGF.fun_zero.congr
      (hUV0.symm.mono fun _ hω ↦ by dsimp at hω ⊢; linarith)
  rcases eq_or_ne K₂ 0 with rfl | hK₂
  · have hV0 : V =ᵐ[P] 0 :=
      (by simpa using hV : HasSubgaussianMGF V 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hUV0 : (fun ω ↦ U ω * V ω) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hV0.mono fun _ hω ↦ by simp [hω]
    simpa [integral_congr_ae hUV0] using HasTwoSidedSubGammaMGF.fun_zero.congr
      (hUV0.symm.mono fun _ hω ↦ by dsimp at hω ⊢; linarith)
  have hK₁p : (0 : ℝ) < K₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK₁)
  have hK₂p : (0 : ℝ) < K₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK₂)
  set U' : Ω → ℝ := fun ω ↦ (K₁ : ℝ)⁻¹ * U ω
  set V' : Ω → ℝ := fun ω ↦ (K₂ : ℝ)⁻¹ * V ω
  have hU' : HasSubgaussianMGF U' 1 P := by
    let a₁ : ℝ≥0 := ⟨((K₁ : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
    have hc : a₁ * K₁ ^ 2 = 1 := by
      apply NNReal.eq; change ((K₁ : ℝ)⁻¹) ^ 2 * (K₁ : ℝ) ^ 2 = 1
      field_simp [hK₁p.ne']
    have hm := hU.const_mul (K₁ : ℝ)⁻¹
    rwa [hc] at hm
  have hV' : HasSubgaussianMGF V' 1 P := by
    let a₂ : ℝ≥0 := ⟨((K₂ : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
    have hc : a₂ * K₂ ^ 2 = 1 := by
      apply NNReal.eq; change ((K₂ : ℝ)⁻¹) ^ 2 * (K₂ : ℝ) ^ 2 = 1
      field_simp [hK₂p.ne']
    have hm := hV.const_mul (K₂ : ℝ)⁻¹
    rwa [hc] at hm
  have hplus : HasSubgaussianMGF (fun ω ↦ (U' ω + V' ω) / 2) 1 P :=
    hasSubgaussianMGF_half_add_dependent hU' hV'
  have hminus : HasSubgaussianMGF (fun ω ↦ (U' ω - V' ω) / 2) 1 P := by
    simpa [sub_eq_add_neg] using hasSubgaussianMGF_half_add_dependent hU' hV'.neg
  have hsq_p : HasTwoSidedSubGammaMGF
      (fun ω ↦ ((U' ω + V' ω) / 2) ^ 2 - ∫ ω', ((U' ω' + V' ω') / 2) ^ 2 ∂P) 256 4 P := by
    simpa using hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF hplus
  have hsq_m : HasTwoSidedSubGammaMGF
      (fun ω ↦ -(((U' ω - V' ω) / 2) ^ 2 - ∫ ω', ((U' ω' - V' ω') / 2) ^ 2 ∂P)) 256 4 P := by
    have h1 := (hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF hminus).symm
    have hv1 : (256 * (1 : ℝ≥0) ^ 2 : ℝ≥0) = 256 := by ext; norm_num
    have hc1 : (4 * (1 : ℝ≥0) : ℝ≥0) = 4 := by ext; norm_num
    rw [hv1, hc1] at h1
    exact h1.congr (.of_forall fun _ ↦ rfl)
  have hsum := hasTwoSidedSubGammaMGF_add_dependent_cov hsq_p hsq_m
  have hpol (ω : Ω) :
      U' ω * V' ω = ((U' ω + V' ω) / 2) ^ 2 - ((U' ω - V' ω) / 2) ^ 2 := by ring
  have hint_p : Integrable (fun ω ↦ ((U' ω + V' ω) / 2) ^ 2) P := (hplus.memLp 2).integrable_sq
  have hint_m : Integrable (fun ω ↦ ((U' ω - V' ω) / 2) ^ 2) P := (hminus.memLp 2).integrable_sq
  have hint_eq : ∫ ω', U' ω' * V' ω' ∂P =
      (∫ ω', ((U' ω' + V' ω') / 2) ^ 2 ∂P) - ∫ ω', ((U' ω' - V' ω') / 2) ^ 2 ∂P := by
    simp_rw [hpol]; exact integral_sub hint_p hint_m
  have hUV' : HasTwoSidedSubGammaMGF (fun ω ↦ U' ω * V' ω - ∫ ω', U' ω' * V' ω' ∂P) 1024 8 P := by
    have hnorm : (2 * ((256 : ℝ≥0) + 256) : ℝ≥0) = 1024 ∧ (2 * (4 : ℝ≥0) : ℝ≥0) = 8 := by
      constructor <;> ext <;> norm_num
    rw [hnorm.1, hnorm.2] at hsum
    exact hsum.congr (.of_forall fun ω ↦ by dsimp only; rw [hint_eq, hpol ω]; ring)
  have hscaled := hUV'.const_mul ((K₁ : ℝ) * (K₂ : ℝ))
  have hK_nn : (‖(K₁ : ℝ) * (K₂ : ℝ)‖₊ : ℝ≥0) = K₁ * K₂ := by
    apply NNReal.eq; simp
  have hv_eq : ‖(K₁ : ℝ) * (K₂ : ℝ)‖₊ ^ 2 * 1024 = 1024 * K₁ ^ 2 * K₂ ^ 2 := by
    rw [hK_nn]; ring
  have hc_eq : ‖(K₁ : ℝ) * (K₂ : ℝ)‖₊ * 8 = 8 * K₁ * K₂ := by
    rw [hK_nn]; ring
  rw [hv_eq, hc_eq] at hscaled
  have hfun_eq : (fun ω ↦ (K₁ : ℝ) * (K₂ : ℝ) * (U' ω * V' ω - ∫ ω', U' ω' * V' ω' ∂P)) =
      fun ω ↦ U ω * V ω - ∫ ω', U ω' * V ω' ∂P := by
    ext ω
    have hmul_uv (ω' : Ω) : (K₁ : ℝ) * (K₂ : ℝ) * (U' ω' * V' ω') = U ω' * V ω' := by
      dsimp only [U', V']; field_simp [hK₁p.ne', hK₂p.ne']
    rw [mul_sub, hmul_uv ω, ← integral_const_mul]
    congr 1; exact integral_congr_ae (.of_forall hmul_uv)
  rwa [hfun_eq] at hscaled

end SubgaussianProduct

/-! ### 4. Single-Direction Norm Concentration and Unit-Sphere Sub-Gaussian Increments -/

section NormAndIncrements

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For an isotropic `σ`-sub-Gaussian vector family with `1 ≤ n` and `1 ≤ d`, the sub-Gaussian
parameter necessarily satisfies `1 ≤ σ`. -/
theorem one_le_sigma_of_isotropic {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ)
    {Z : Fin n → Ω → Fin d → ℝ}
    (hsubg : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (Z i ω))
        ⟨(∑ j : Fin d, v j ^ 2) * σ ^ 2, by positivity⟩ P)
    (hiso : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      ∫ ω, (dotProduct v (Z i ω)) ^ 2 ∂P = ∑ j : Fin d, v j ^ 2) :
    1 ≤ σ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin d := ⟨0, by omega⟩
  let e : Fin d → ℝ := Pi.single j₀ 1
  have he_sq : ∑ j : Fin d, e j ^ 2 = 1 := by simp [e, Pi.single_apply]
  have hle := (hsubg i₀ e).integral_sq_le
  rw [hiso i₀ e] at hle
  change ∑ j : Fin d, e j ^ 2 ≤ (∑ j : Fin d, e j ^ 2) * σ ^ 2 at hle
  rw [he_sq, one_mul] at hle
  nlinarith

private lemma abs_sq_sub_one_ge_max {z u : ℝ} (hz : 0 ≤ z) (hu : 0 < u) (h : u ≤ |z - 1|) :
    max u (u ^ 2) ≤ |z ^ 2 - 1| := by
  have hfac : |z ^ 2 - 1| = |z - 1| * (z + 1) := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ z + 1)]
  rw [hfac]
  rcases le_or_gt 1 z with h1 | h1
  · rw [abs_of_nonneg (by linarith)] at h ⊢
    exact max_le (by nlinarith) (by nlinarith)
  · rw [abs_of_neg (by linarith)] at h ⊢
    have hu1 : u ≤ 1 := by linarith
    exact max_le (by nlinarith) (by nlinarith)

private lemma bernstein_norm_exp_le {n : ℕ} (hn : 1 ≤ n) {σ u : ℝ} (hσ1 : 1 ≤ σ) (hu : 0 < u) :
    Real.exp (-(max u (u ^ 2)) ^ 2 /
        (2 * (256 * σ ^ 4 / (n : ℝ) + (4 * σ ^ 2 / (n : ℝ)) * max u (u ^ 2)))) ≤
      Real.exp (-(n : ℝ) * u ^ 2 / (520 * σ ^ 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hσ_pos : 0 < σ := by linarith
  set δ : ℝ := max u (u ^ 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le hu (le_max_left _ _)
  have hden_pos : 0 < 2 * (256 * σ ^ 4 / (n : ℝ) + 4 * σ ^ 2 / (n : ℝ) * δ) := by positivity
  refine Real.exp_le_exp.mpr ?_
  rw [show -(n : ℝ) * u ^ 2 / (520 * σ ^ 4) = -((n : ℝ) * u ^ 2 / (520 * σ ^ 4)) by ring,
    show -δ ^ 2 / (2 * (256 * σ ^ 4 / (n : ℝ) + 4 * σ ^ 2 / (n : ℝ) * δ)) =
      -(δ ^ 2 / (2 * (256 * σ ^ 4 / (n : ℝ) + 4 * σ ^ 2 / (n : ℝ) * δ))) by ring,
    neg_le_neg_iff, div_le_div_iff₀ (by positivity) hden_pos]
  have hσ2 : 1 ≤ σ ^ 2 := by nlinarith
  have hkey : u ^ 2 * (512 * σ ^ 4 + 8 * σ ^ 2 * δ) ≤ 520 * σ ^ 4 * δ ^ 2 := by
    rcases le_or_gt u 1 with hu1 | hu1
    · have hδ_eq : δ = u := max_eq_left (by nlinarith)
      rw [hδ_eq]
      have h1 : σ ^ 2 * u ≤ σ ^ 4 := by nlinarith [sq_nonneg σ]
      nlinarith [sq_nonneg u]
    · have hδ_eq : δ = u ^ 2 := max_eq_right (by nlinarith)
      rw [hδ_eq]
      have hu2 : 1 ≤ u ^ 2 := by nlinarith
      rcases le_or_gt (u ^ 2) (σ ^ 2) with hus | hus
      · have hu4 : u ^ 2 ≤ u ^ 4 := by nlinarith [sq_nonneg u]
        have h1 : 512 * σ ^ 4 + 8 * σ ^ 2 * u ^ 2 ≤ 520 * σ ^ 4 := by nlinarith [sq_nonneg σ]
        nlinarith [sq_nonneg u, pow_nonneg hσ_pos.le 4]
      · have hσ24 : σ ^ 2 ≤ σ ^ 4 := by nlinarith [sq_nonneg σ]
        have h1 : 512 * σ ^ 4 + 8 * σ ^ 2 * u ^ 2 ≤ 520 * σ ^ 2 * u ^ 2 := by
          nlinarith [sq_nonneg σ, sq_nonneg u]
        have h2 : 520 * σ ^ 2 * u ^ 4 ≤ 520 * σ ^ 4 * u ^ 4 := by
          nlinarith [pow_nonneg hu.le 4]
        nlinarith [sq_nonneg u, sq_nonneg σ]
  have hmul : (n : ℝ) * u ^ 2 * (2 * (256 * σ ^ 4 / (n : ℝ) + 4 * σ ^ 2 / (n : ℝ) * δ)) =
      u ^ 2 * (512 * σ ^ 4 + 8 * σ ^ 2 * δ) := by field_simp [hn_pos.ne']; ring
  rw [hmul]; linarith [hkey]

/-- **Single-direction all-regime sub-Gaussian Euclidean norm concentration**: for mutually
independent isotropic `σ`-sub-Gaussian vectors `Z_1, ..., Z_n` (`1 ≤ n`, `1 ≤ σ`) and any unit
vector `η` (`euclideanDist d η 0 = 1`), every `u > 0` satisfies
`P.real {ω | u ≤ |empCovSqrtNorm Z η ω - 1|} ≤ 2 * exp (-(n * u^2) / (520 * σ^4))`. -/
theorem measureReal_abs_empCovSqrtNorm_sub_one_ge_le {n d : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {Z : Fin n → Ω → Fin d → ℝ} (hind : iIndepFun Z P)
    (hsubg : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (Z i ω))
        ⟨(∑ j : Fin d, v j ^ 2) * σ ^ 2, by positivity⟩ P)
    (hiso : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      ∫ ω, (dotProduct v (Z i ω)) ^ 2 ∂P = ∑ j : Fin d, v j ^ 2)
    {η : Fin d → ℝ} (hη : euclideanDist d η 0 = 1) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ |empCovSqrtNorm Z η ω - 1|} ≤
      2 * Real.exp (-(n : ℝ) * u ^ 2 / (520 * σ ^ 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hσ_nn : 0 ≤ σ := by linarith
  have hη_sq : ∑ j : Fin d, η j ^ 2 = 1 := by
    rw [sum_sq_eq_euclideanDist_zero_sq, hη, one_pow]
  have hind_sq : iIndepFun (fun i ω ↦ (dotProduct η (Z i ω)) ^ 2 - 1) P :=
    hind.comp (fun _ z ↦ (dotProduct η z) ^ 2 - 1) fun _ ↦ by
      unfold dotProduct; fun_prop
  let v₁ : ℝ≥0 := ⟨256 * σ ^ 4, by positivity⟩
  let c₁ : ℝ≥0 := ⟨4 * σ ^ 2, by positivity⟩
  have hterm (i : Fin n) :
      HasTwoSidedSubGammaMGF (fun ω ↦ (dotProduct η (Z i ω)) ^ 2 - 1) v₁ c₁ P := by
    let kσ : ℝ≥0 := ⟨σ ^ 2, by positivity⟩
    have hsg_i : HasSubgaussianMGF (fun ω ↦ dotProduct η (Z i ω)) kσ P := by
      simpa [hη_sq, kσ] using hsubg i η
    have hsq := hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF hsg_i
    rw [hiso i η, hη_sq] at hsq
    have hv_eq : 256 * kσ ^ 2 = v₁ := by
      apply NNReal.eq; change 256 * (σ ^ 2) ^ 2 = 256 * σ ^ 4; ring
    have hc_eq : 4 * kσ = c₁ := by
      apply NNReal.eq; change 4 * σ ^ 2 = 4 * σ ^ 2; rfl
    rwa [hv_eq, hc_eq] at hsq
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_sq (s := Finset.univ)
    (fun i _ ↦ hterm i)
  have havg := hsum.const_mul (n : ℝ)⁻¹
  have hfun_eq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((dotProduct η (Z i ω)) ^ 2 - 1)) =
      fun ω ↦ empCovSqrtNorm Z η ω ^ 2 - 1 := by
    ext ω
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hn_pos.ne', empCovSqrtNorm_def,
      Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  rw [hfun_eq] at havg
  set δ : ℝ := max u (u ^ 2)
  have hδ_nn : 0 ≤ δ := le_trans hu.le (le_max_left _ _)
  have hsub : {ω | u ≤ |empCovSqrtNorm Z η ω - 1|} ⊆
      {ω | δ ≤ |empCovSqrtNorm Z η ω ^ 2 - 1|} := fun ω hω ↦
    abs_sq_sub_one_ge_max (empCovSqrtNorm_nonneg Z η ω) hu hω
  have htail := (measureReal_mono hsub).trans (havg.measureReal_abs_ge_le hδ_nn)
  have hv_coe : ((‖(n : ℝ)⁻¹‖₊ ^ 2 * ∑ _i : Fin n, v₁ : ℝ≥0) : ℝ) =
      256 * σ ^ 4 / (n : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_sum]
    simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (256 * σ ^ 4)) = 256 * σ ^ 4 / (n : ℝ)
    field_simp [hn_pos.ne']
  have hc_coe : ((‖(n : ℝ)⁻¹‖₊ * (Finset.univ : Finset (Fin n)).sup (fun _ ↦ c₁) : ℝ≥0) : ℝ) =
      4 * σ ^ 2 / (n : ℝ) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    rw [NNReal.coe_mul, Finset.sup_const hne]
    simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
    change (n : ℝ)⁻¹ * (4 * σ ^ 2) = 4 * σ ^ 2 / (n : ℝ)
    ring
  rw [hv_coe, hc_coe] at htail
  exact htail.trans (mul_le_mul_of_nonneg_left (bernstein_norm_exp_le hn hσ1 hu) zero_le_two)

omit [MeasurableSpace Ω] in
private lemma empCovSqrtNorm_sub_le {n d : ℕ} (Z : Fin n → Ω → Fin d → ℝ)
    (x y : Fin d → ℝ) (ω : Ω) :
    |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω| ≤ empCovSqrtNorm Z (x - y) ω := by
  have hnorm (v : Fin d → ℝ) :
      empCovSqrtNorm Z v ω =
        ‖WithLp.toLp 2 (fun i : Fin n ↦ ((Real.sqrt n)⁻¹ * dotProduct v (Z i ω)))‖ := by
    rw [empCovSqrtNorm_def, EuclideanSpace.norm_eq]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsub :
      WithLp.toLp 2 (fun i : Fin n ↦ ((Real.sqrt n)⁻¹ * dotProduct x (Z i ω))) -
        WithLp.toLp 2 (fun i : Fin n ↦ ((Real.sqrt n)⁻¹ * dotProduct y (Z i ω))) =
      WithLp.toLp 2 (fun i : Fin n ↦ ((Real.sqrt n)⁻¹ * dotProduct (x - y) (Z i ω))) := by
    ext i; simp only [PiLp.sub_apply, sub_dotProduct, mul_sub]
  rw [hnorm x, hnorm y, hnorm (x - y), ← hsub]
  exact abs_norm_sub_norm_le _ _

omit [MeasurableSpace Ω] in
private lemma empCovSqrtNorm_smul {n d : ℕ} (Z : Fin n → Ω → Fin d → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (v : Fin d → ℝ) (ω : Ω) :
    empCovSqrtNorm Z (c • v) ω = c * empCovSqrtNorm Z v ω := by
  rw [empCovSqrtNorm_def, empCovSqrtNorm_def]
  have hrad : (n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct (c • v) (Z i ω)) ^ 2 =
      c ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (dotProduct v (Z i ω)) ^ 2) := by
    rw [mul_left_comm]
    refine congrArg ((n : ℝ)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, mul_pow]
  rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma four_exp_le_two_exp_half {s A : ℝ} (hA : 0 < A) {p : ℝ} (hp1 : p ≤ 1)
    (hp : p ≤ 4 * Real.exp (-s ^ 2 / A)) :
    p ≤ 2 * Real.exp (-s ^ 2 / (2 * A)) := by
  rcases le_or_gt (s ^ 2 / (2 * A)) (Real.log 2) with hle | hgt
  · refine hp1.trans ?_
    have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-s ^ 2 / (2 * A)) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    rw [Real.exp_neg, Real.exp_log zero_lt_two] at h1
    linarith
  · refine hp.trans ?_
    have h1 : 2 * Real.exp (-s ^ 2 / (2 * A)) ≤ 1 := by
      have h2 : Real.exp (-s ^ 2 / (2 * A)) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      rw [Real.exp_neg, Real.exp_log zero_lt_two] at h2
      linarith
    have hsplit : Real.exp (-s ^ 2 / A) =
        Real.exp (-s ^ 2 / (2 * A)) * Real.exp (-s ^ 2 / (2 * A)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hA.ne']; ring
    rw [hsplit]; nlinarith [Real.exp_pos (-s ^ 2 / (2 * A))]

/-- **Sub-Gaussian increments of `empCovSqrtNorm` on the unit sphere**:
for mutually independent isotropic `σ`-sub-Gaussian vectors `Z_1, ..., Z_n` (`1 ≤ n`, `1 ≤ σ`),
`empCovSqrtNorm Z` satisfies `HasBernsteinIncrements` on the unit sphere
`{η : Fin d → ℝ | euclideanDist d η 0 = 1}` with `d₁ = 0` and
`d₂ x y = (257 * σ ^ 2 / √n) * euclideanDist d x y`. -/
theorem hasBernsteinIncrements_empCovSqrtNorm {n d : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {Z : Fin n → Ω → Fin d → ℝ} (hind : iIndepFun Z P)
    (hsubg : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (Z i ω))
        ⟨(∑ j : Fin d, v j ^ 2) * σ ^ 2, by positivity⟩ P)
    (hiso : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      ∫ ω, (dotProduct v (Z i ω)) ^ 2 ∂P = ∑ j : Fin d, v j ^ 2) :
    HasBernsteinIncrements P {η : Fin d → ℝ | euclideanDist d η 0 = 1}
      (fun _ _ ↦ 0)
      (fun x y ↦ (257 * σ ^ 2 / Real.sqrt n) * euclideanDist d x y)
      (empCovSqrtNorm Z) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hσ_pos : 0 < σ := by linarith
  let c₀ : ℝ := 257 * σ ^ 2 / Real.sqrt n
  have hc₀_pos : 0 < c₀ := by positivity
  refine hasBernsteinIncrements_of_subGaussian_tail
    (fun x _ y _ ↦ mul_nonneg hc₀_pos.le (euclideanDist_nonneg d x y))
    (fun x _ y _ t ht h0 ↦ ?_) (fun x hx y hy t ht hpos ↦ ?_)
  · have hxy : x = y := euclideanDist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc₀_pos.ne')
    subst hxy
    have hempty : {ω | t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z x ω|} = ∅ := by
      ext ω; simp [not_le.mpr ht]
    rw [hempty]; simp
  · have hx1 : euclideanDist d x 0 = 1 := hx
    have hy1 : euclideanDist d y 0 = 1 := hy
    have hxy_pos : 0 < euclideanDist d x y := by
      rcases eq_or_lt_of_le (euclideanDist_nonneg d x y) with h0 | hlt
      · exfalso; linarith [show c₀ * euclideanDist d x y = 0 by rw [← h0, mul_zero]]
      · exact hlt
    set s : ℝ := t * Real.sqrt n / euclideanDist d x y
    have hs_pos : 0 < s := by positivity
    have ht_eq : t = (s / Real.sqrt n) * euclideanDist d x y := by
      dsimp only [s]; field_simp [hsn_pos.ne', hxy_pos.ne']
    let u : Fin d → ℝ := (euclideanDist d x y)⁻¹ • (x - y)
    have hu_unit : euclideanDist d u 0 = 1 := by
      have hsq : ∑ j : Fin d, u j ^ 2 = 1 := by
        have : ∑ j : Fin d, u j ^ 2 =
            ((euclideanDist d x y)⁻¹) ^ 2 * ∑ j : Fin d, (x j - y j) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [u, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_pow]
        rw [this, show ∑ j : Fin d, (x j - y j) ^ 2 = euclideanDist d x y ^ 2 by
          rw [euclideanDist_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]]
        field_simp [hxy_pos.ne']
      rw [euclideanDist_def]; simp [hsq]
    have h4 : P.real {ω | t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω|} ≤
        4 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) := by
      rcases le_or_gt s (2 * Real.sqrt n) with hs_le | hs_gt
      · -- Case A: 0 < s ≤ 2 √n
        let w : Fin d → ℝ := x + y
        have hw_norm : ∑ j : Fin d, w j ^ 2 ≤ 4 := by
          have hw_dist : euclideanDist d w 0 ≤ 2 := by
            have heq : euclideanDist d w 0 = euclideanDist d x (-y) := by
              rw [euclideanDist_def, euclideanDist_def]
              exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
                simp [w, sub_neg_eq_add])
            have hny : euclideanDist d 0 (-y) = 1 := by
              rw [euclideanDist_def]
              have hsum : ∑ j : Fin d, ((0 : Fin d → ℝ) j - (-y) j) ^ 2 =
                  ∑ j : Fin d, (y j - (0 : Fin d → ℝ) j) ^ 2 :=
                Finset.sum_congr rfl fun j _ ↦ by simp
              rw [hsum, ← euclideanDist_def, hy1]
            linarith [euclideanDist_triangle d x 0 (-y), hx1, hny]
          rw [sum_sq_eq_euclideanDist_zero_sq]
          nlinarith [euclideanDist_nonneg d w 0]
        have hsub_union : {ω | t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω|} ⊆
            {ω | (1 / 2 : ℝ) ≤ |empCovSqrtNorm Z x ω - 1|} ∪
            {ω | s / (2 * Real.sqrt n) ≤
              |(n : ℝ)⁻¹ * ∑ i : Fin n, dotProduct u (Z i ω) * dotProduct w (Z i ω)|} := by
          intro ω hω
          by_cases hx_lo : empCovSqrtNorm Z x ω < 1 / 2
          · refine Or.inl ?_
            change (1 / 2 : ℝ) ≤ |empCovSqrtNorm Z x ω - 1|
            rw [abs_of_neg (by linarith)]; linarith
          · push Not at hx_lo
            refine Or.inr ?_
            have hsum_ge : 1 / 2 ≤ empCovSqrtNorm Z x ω + empCovSqrtNorm Z y ω := by
              linarith [empCovSqrtNorm_nonneg Z y ω]
            have hsq_diff : empCovSqrtNorm Z x ω ^ 2 - empCovSqrtNorm Z y ω ^ 2 =
                euclideanDist d x y *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, dotProduct u (Z i ω) * dotProduct w (Z i ω)) := by
              rw [empCovSqrtNorm_def, empCovSqrtNorm_def,
                Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
                Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
                ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm]
              refine congrArg ((n : ℝ)⁻¹ * ·) ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have huw : euclideanDist d x y * (dotProduct u (Z i ω) * dotProduct w (Z i ω)) =
                  dotProduct (x - y) (Z i ω) * dotProduct (x + y) (Z i ω) := by
                simp only [u, w, smul_dotProduct, smul_eq_mul]
                field_simp [hxy_pos.ne']
              rw [huw, sub_dotProduct, add_dotProduct]; ring
            have hω' : t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω| := hω
            have hprod : (1 / 2 : ℝ) * t ≤
                |empCovSqrtNorm Z x ω ^ 2 - empCovSqrtNorm Z y ω ^ 2| := by
              rw [show empCovSqrtNorm Z x ω ^ 2 - empCovSqrtNorm Z y ω ^ 2 =
                  (empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω) *
                    (empCovSqrtNorm Z x ω + empCovSqrtNorm Z y ω) by ring,
                abs_mul,
                abs_of_nonneg (by linarith : 0 ≤ empCovSqrtNorm Z x ω + empCovSqrtNorm Z y ω)]
              nlinarith [hω', ht, hsum_ge]
            rw [hsq_diff, abs_mul, abs_of_pos hxy_pos, ht_eq] at hprod
            have hdiv : (s / (2 * Real.sqrt n)) * euclideanDist d x y ≤
                euclideanDist d x y *
                  |(n : ℝ)⁻¹ * ∑ i : Fin n, dotProduct u (Z i ω) * dotProduct w (Z i ω)| := by
              have hlhs : (s / (2 * Real.sqrt n)) * euclideanDist d x y =
                  (1 / 2 : ℝ) * (s / Real.sqrt n * euclideanDist d x y) := by ring
              linarith
            change s / (2 * Real.sqrt n) ≤ _
            nlinarith [hxy_pos]
        have hP1 : P.real {ω | (1 / 2 : ℝ) ≤ |empCovSqrtNorm Z x ω - 1|} ≤
            2 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) := by
          refine (measureReal_abs_empCovSqrtNorm_sub_one_ge_le hn hσ1 hind hsubg hiso hx1
            (by norm_num : (0 : ℝ) < 1 / 2)).trans ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          rw [show -(n : ℝ) * (1 / 2 : ℝ) ^ 2 / (520 * σ ^ 4) =
              -((n : ℝ) / (2080 * σ ^ 4)) by ring,
            show -s ^ 2 / (32896 * σ ^ 4) = -(s ^ 2 / (32896 * σ ^ 4)) by ring,
            neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
          have hs2 : s ^ 2 ≤ 4 * (n : ℝ) := by
            have h := pow_le_pow_left₀ hs_pos.le hs_le 2
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h
            linarith
          nlinarith [pow_nonneg hσ_pos.le 4]
        have hP2 : P.real {ω | s / (2 * Real.sqrt n) ≤
            |(n : ℝ)⁻¹ * ∑ i : Fin n, dotProduct u (Z i ω) * dotProduct w (Z i ω)|} ≤
            2 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) := by
          have hind_uw : iIndepFun (fun i ω ↦ dotProduct u (Z i ω) * dotProduct w (Z i ω)) P :=
            hind.comp (fun _ z ↦ dotProduct u z * dotProduct w z) fun _ ↦ by
              unfold dotProduct; fun_prop
          have hu_sq : ∑ j : Fin d, u j ^ 2 = 1 := by
            rw [sum_sq_eq_euclideanDist_zero_sq, hu_unit, one_pow]
          have hmean0 (i : Fin n) :
              ∫ ω, dotProduct u (Z i ω) * dotProduct w (Z i ω) ∂P = 0 := by
            have hpt (ω : Ω) : dotProduct u (Z i ω) * dotProduct w (Z i ω) =
                (euclideanDist d x y)⁻¹ *
                  ((dotProduct x (Z i ω)) ^ 2 - (dotProduct y (Z i ω)) ^ 2) := by
              simp only [u, w, smul_dotProduct, smul_eq_mul, sub_dotProduct, add_dotProduct]; ring
            simp_rw [hpt]
            rw [integral_const_mul,
              integral_sub (((hsubg i x).memLp 2).integrable_sq)
                (((hsubg i y).memLp 2).integrable_sq),
              hiso i x, hiso i y, sum_sq_eq_euclideanDist_zero_sq, sum_sq_eq_euclideanDist_zero_sq,
              hx1, hy1, sub_self, mul_zero]
          let v₀ : ℝ≥0 := ⟨4096 * σ ^ 4, by positivity⟩
          let c₁ : ℝ≥0 := ⟨16 * σ ^ 2, by positivity⟩
          let k₁ : ℝ≥0 := ⟨σ, hσ_pos.le⟩
          let k₂ : ℝ≥0 := ⟨2 * σ, by positivity⟩
          have hterm (i : Fin n) :
              HasTwoSidedSubGammaMGF (fun ω ↦ dotProduct u (Z i ω) * dotProduct w (Z i ω))
                v₀ c₁ P := by
            have hsg_u : HasSubgaussianMGF (fun ω ↦ dotProduct u (Z i ω)) (k₁ ^ 2) P := by
              have hc : (⟨(∑ j : Fin d, u j ^ 2) * σ ^ 2, by positivity⟩ : ℝ≥0) = k₁ ^ 2 := by
                apply NNReal.eq; change (∑ j : Fin d, u j ^ 2) * σ ^ 2 = σ ^ 2
                rw [hu_sq, one_mul]
              exact hc ▸ hsubg i u
            have hsg_w : HasSubgaussianMGF (fun ω ↦ dotProduct w (Z i ω)) (k₂ ^ 2) P := by
              refine (hsubg i w).mono ?_
              change (∑ j : Fin d, w j ^ 2) * σ ^ 2 ≤ (2 * σ) ^ 2
              nlinarith [sq_nonneg σ]
            have hp := hasTwoSidedSubGammaMGF_mul_sub_integral_of_hasSubgaussianMGF hsg_u hsg_w
            simp_rw [hmean0 i, sub_zero] at hp
            have hv_eq : 1024 * k₁ ^ 2 * k₂ ^ 2 = v₀ := by
              apply NNReal.eq; change 1024 * σ ^ 2 * (2 * σ) ^ 2 = 4096 * σ ^ 4; ring
            have hc_eq : 8 * k₁ * k₂ = c₁ := by
              apply NNReal.eq; change 8 * σ * (2 * σ) = 16 * σ ^ 2; ring
            rwa [hv_eq, hc_eq] at hp
          have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind_uw (s := Finset.univ)
            (fun i _ ↦ hterm i)
          have havg := hsum.const_mul (n : ℝ)⁻¹
          have htail := havg.measureReal_abs_ge_le (t := s / (2 * Real.sqrt n)) (by positivity)
          have hv_coe : ((‖(n : ℝ)⁻¹‖₊ ^ 2 * ∑ _i : Fin n, v₀ : ℝ≥0) : ℝ) =
              4096 * σ ^ 4 / (n : ℝ) := by
            rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_sum]
            simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            change ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (4096 * σ ^ 4)) = 4096 * σ ^ 4 / (n : ℝ)
            field_simp [hn_pos.ne']
          have hc_coe :
              ((‖(n : ℝ)⁻¹‖₊ * (Finset.univ : Finset (Fin n)).sup (fun _ ↦ c₁) : ℝ≥0) : ℝ) =
                16 * σ ^ 2 / (n : ℝ) := by
            have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
              Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
            rw [NNReal.coe_mul, Finset.sup_const hne]
            simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
            change (n : ℝ)⁻¹ * (16 * σ ^ 2) = 16 * σ ^ 2 / (n : ℝ)
            ring
          rw [hv_coe, hc_coe] at htail
          refine htail.trans ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
          set τ : ℝ := s / (2 * Real.sqrt n)
          have hτ1 : τ ≤ 1 := (div_le_one (by positivity)).mpr hs_le
          have hden_le : 2 * (4096 * σ ^ 4 / (n : ℝ) + 16 * σ ^ 2 / (n : ℝ) * τ) ≤
              8224 * σ ^ 4 / (n : ℝ) := by
            have hσ24 : σ ^ 2 * τ ≤ σ ^ 4 := by
              have hσ2 : 1 ≤ σ ^ 2 := by nlinarith
              nlinarith [sq_nonneg σ]
            rw [show 2 * (4096 * σ ^ 4 / (n : ℝ) + 16 * σ ^ 2 / (n : ℝ) * τ) =
                (8192 * σ ^ 4 + 32 * (σ ^ 2 * τ)) / (n : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
          have hτ2 : τ ^ 2 = s ^ 2 / (4 * (n : ℝ)) := by
            dsimp only [τ]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
          rw [show -τ ^ 2 / (2 * (4096 * σ ^ 4 / (n : ℝ) + 16 * σ ^ 2 / (n : ℝ) * τ)) =
              -(τ ^ 2 / (2 * (4096 * σ ^ 4 / (n : ℝ) + 16 * σ ^ 2 / (n : ℝ) * τ))) by ring,
            show -s ^ 2 / (32896 * σ ^ 4) = -(s ^ 2 / (32896 * σ ^ 4)) by ring,
            neg_le_neg_iff]
          calc s ^ 2 / (32896 * σ ^ 4)
              = τ ^ 2 / (8224 * σ ^ 4 / (n : ℝ)) := by
                rw [hτ2]; field_simp [hn_pos.ne', hσ_pos.ne']; ring
            _ ≤ τ ^ 2 / (2 * (4096 * σ ^ 4 / (n : ℝ) + 16 * σ ^ 2 / (n : ℝ) * τ)) :=
                div_le_div_of_nonneg_left (sq_nonneg τ) (by positivity) hden_le
        calc P.real {ω | t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω|}
            ≤ P.real {ω | (1 / 2 : ℝ) ≤ |empCovSqrtNorm Z x ω - 1|} +
                P.real {ω | s / (2 * Real.sqrt n) ≤
                  |(n : ℝ)⁻¹ * ∑ i : Fin n, dotProduct u (Z i ω) * dotProduct w (Z i ω)|} :=
              (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
          _ ≤ 2 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) +
                2 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) := add_le_add hP1 hP2
          _ = 4 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) := by ring
      · -- Case B: s > 2 √n
        have hsub : {ω | t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω|} ⊆
            {ω | s / (2 * Real.sqrt n) ≤ |empCovSqrtNorm Z u ω - 1|} := fun ω hω ↦ by
          have hω' : t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω| := hω
          have htri := empCovSqrtNorm_sub_le Z x y ω
          have hsm : empCovSqrtNorm Z (x - y) ω =
              euclideanDist d x y * empCovSqrtNorm Z u ω := by
            have heq : x - y = euclideanDist d x y • u := by
              ext j; simp only [u, Pi.smul_apply, smul_eq_mul]
              field_simp [hxy_pos.ne']
            rw [heq, empCovSqrtNorm_smul Z hxy_pos.le u ω]
          rw [hsm] at htri
          rw [ht_eq] at hω'
          have hge : s / Real.sqrt n ≤ empCovSqrtNorm Z u ω := by nlinarith [hxy_pos, htri, hω']
          have h1 : 1 < s / (2 * Real.sqrt n) := (one_lt_div (by positivity)).mpr hs_gt
          have hsub1 : s / (2 * Real.sqrt n) ≤ empCovSqrtNorm Z u ω - 1 := by
            have : s / Real.sqrt n = 2 * (s / (2 * Real.sqrt n)) := by ring
            linarith
          exact hsub1.trans (le_abs_self _)
        have hnorm := (measureReal_mono hsub).trans
          (measureReal_abs_empCovSqrtNorm_sub_one_ge_le hn hσ1 hind hsubg hiso hu_unit
            (by positivity : 0 < s / (2 * Real.sqrt n)))
        refine hnorm.trans ?_
        have hexp : -(n : ℝ) * (s / (2 * Real.sqrt n)) ^ 2 / (520 * σ ^ 4) ≤
            -s ^ 2 / (32896 * σ ^ 4) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
            show -(n : ℝ) * (s ^ 2 / (2 ^ 2 * (n : ℝ))) / (520 * σ ^ 4) =
              -(s ^ 2 / (2080 * σ ^ 4)) by field_simp [hn_pos.ne']; ring,
            show -s ^ 2 / (32896 * σ ^ 4) = -(s ^ 2 / (32896 * σ ^ 4)) by ring,
            neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg s) (by positivity)
            (by nlinarith [pow_pos hσ_pos 4])
        have h24 : 2 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) ≤
            4 * Real.exp (-s ^ 2 / (32896 * σ ^ 4)) := by
          linarith [Real.exp_pos (-s ^ 2 / (32896 * σ ^ 4))]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two).trans h24
    have h2 := four_exp_le_two_exp_half (by positivity : (0 : ℝ) < 32896 * σ ^ 4)
      (by have := measureReal_mono (μ := P) (Set.subset_univ
            {ω | t ≤ |empCovSqrtNorm Z x ω - empCovSqrtNorm Z y ω|})
          rwa [probReal_univ] at this) h4
    refine h2.trans ?_
    gcongr
    rw [show -s ^ 2 / (2 * (32896 * σ ^ 4)) = -(s ^ 2 / (65792 * σ ^ 4)) by ring,
      neg_le_neg_iff]
    have hsq : t ^ 2 / (c₀ * euclideanDist d x y) ^ 2 = s ^ 2 / (66049 * σ ^ 4) := by
      rw [ht_eq]; dsimp only [c₀]
      field_simp [hsn_pos.ne', hxy_pos.ne', hσ_pos.ne']
      ring
    rw [hsq]
    exact div_le_div_of_nonneg_left (sq_nonneg s) (by positivity)
      (by nlinarith [pow_pos hσ_pos 4])

end NormAndIncrements

/-! ### 5. Vershynin Matrix Deviation and Pilanci–Wainwright Covariance Supremum -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma isBounded_of_subset_unitSphere {d : ℕ} {Y : Set (Fin d → ℝ)}
    (hY : ∀ η ∈ Y, euclideanDist d η 0 = 1) : Bornology.IsBounded Y := by
  refine Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mpr ⟨1, fun η hη ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hj : |η j| ^ 2 ≤ 1 := by
    rw [sq_abs]
    calc η j ^ 2 ≤ ∑ k : Fin d, η k ^ 2 :=
          Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      _ = euclideanDist d η 0 ^ 2 := sum_sq_eq_euclideanDist_zero_sq η
      _ = 1 := by rw [hY η hη, one_pow]
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (η j)]

/-- **Vershynin's Sub-Gaussian Matrix Deviation Inequality**:
let `Z : Fin n → Ω → Fin d → ℝ` (`1 ≤ n`) be mutually independent isotropic `σ`-sub-Gaussian
random vectors (`1 ≤ σ`), and let `Y ⊆ {η : Fin d → ℝ | euclideanDist d η 0 = 1}` be any nonempty
subset of the Euclidean unit sphere. Then for every `u > 0`,
`P.real {ω | 6600000000000 * σ^2 * (gaussianAbsWidth d Y / √n + √(u / n)) <`
`  sup_{η ∈ Y} |empCovSqrtNorm Z η ω - 1|} ≤ 6 * exp (-u)`. -/
theorem subgaussian_empCovSqrtNorm_sup_tail_lt {n d : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {Z : Fin n → Ω → Fin d → ℝ} (hind : iIndepFun Z P)
    (hsubg : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (Z i ω))
        ⟨(∑ j : Fin d, v j ^ 2) * σ ^ 2, by positivity⟩ P)
    (hiso : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      ∫ ω, (dotProduct v (Z i ω)) ^ 2 ∂P = ∑ j : Fin d, v j ^ 2)
    {Y : Set (Fin d → ℝ)} (hYne : Y.Nonempty) (hYsphere : ∀ η ∈ Y, euclideanDist d η 0 = 1)
    {u : ℝ} (hu : 0 < u) :
    P.real {ω | (6600000000000 : ℝ) * σ ^ 2 *
          (gaussianAbsWidth d Y / Real.sqrt n + Real.sqrt (u / (n : ℝ))) <
        sSup ((fun η : Fin d → ℝ ↦ |empCovSqrtNorm Z η ω - 1|) '' Y)} ≤
      6 * Real.exp (-u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hσ_pos : 0 < σ := by linarith
  obtain ⟨η₀, hη₀⟩ := hYne
  have hYbdd : Bornology.IsBounded Y := isBounded_of_subset_unitSphere hYsphere
  let c₀ : ℝ := 257 * σ ^ 2 / Real.sqrt n
  have hc₀_pos : 0 < c₀ := by positivity
  let d₂ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x y ↦ c₀ * euclideanDist d x y
  have hX_bern : HasBernsteinIncrements P Y (fun _ _ ↦ 0) d₂
      (fun η ω ↦ empCovSqrtNorm Z η ω - 1) := by
    have hbase := hasBernsteinIncrements_empCovSqrtNorm hn hσ1 hind hsubg hiso
    rw [hasBernsteinIncrements_def] at hbase ⊢
    intro s hs t ht v hv r hr h1 h2
    have hdiff : ∀ ω, (empCovSqrtNorm Z s ω - 1) - (empCovSqrtNorm Z t ω - 1) =
        empCovSqrtNorm Z s ω - empCovSqrtNorm Z t ω := fun _ ↦ by ring
    simp_rw [hdiff]
    exact hbase s (hYsphere s hs) t (hYsphere t ht) v hv r hr h1 h2
  have hfin₁ : ennrealGamma 1 Y (fun _ _ ↦ ENNReal.ofReal 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.zero_ne_top ?_
    rw [ennrealGamma_of_nonempty ⟨η₀, hη₀⟩]
    exact (iInf₂_le (fun _ ↦ {η₀}) (isAdmissibleSeq_const_singleton hη₀)).trans (by simp)
  have hfin₂ : ennrealGamma 2 Y (fun x y ↦ ENNReal.ofReal (d₂ x y)) ≠ ⊤ := by
    have hmul : ennrealGamma 2 Y (fun x y ↦ ENNReal.ofReal (d₂ x y)) =
        ENNReal.ofReal c₀ * ennrealGamma 2 Y (fun x y ↦ ENNReal.ofReal (euclideanDist d x y)) := by
      rw [← ennrealGamma_const_mul ENNReal.ofReal_ne_top]
      congr 1; funext x y; exact ENNReal.ofReal_mul hc₀_pos.le
    rw [hmul]
    have hdist : weightedEuclideanDist (fun _ : Fin d ↦ (1 : ℝ)) = euclideanDist d := by
      ext x y; exact weightedEuclideanDist_one x y
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top <| by
      simpa [hdist] using ennrealGamma_two_weighted_ne_top_of_isBounded
        (μ := fun _ : Fin d ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hYbdd
  have hΔ₂ : ∀ η ∈ Y, d₂ η η₀ ≤ 2 * c₀ := fun η hη ↦ by
    have htri : euclideanDist d η η₀ ≤ 2 := by
      have h0 : euclideanDist d 0 η₀ = 1 := by
        rw [euclideanDist_comm, hYsphere η₀ hη₀]
      linarith [euclideanDist_triangle d η 0 η₀, hYsphere η hη, h0]
    dsimp only [d₂]; nlinarith [hc₀_pos]
  set r₀ : ℝ := Real.sqrt (520 * σ ^ 4 * u / (n : ℝ))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hbase_tail : P.real {ω | r₀ < |empCovSqrtNorm Z η₀ ω - 1|} ≤ 2 * Real.exp (-u) := by
    have hsub : {ω | r₀ < |empCovSqrtNorm Z η₀ ω - 1|} ⊆
        {ω | r₀ ≤ |empCovSqrtNorm Z η₀ ω - 1|} := fun _ (h : _ < _) ↦ h.le
    refine (measureReal_mono hsub).trans <|
      (measureReal_abs_empCovSqrtNorm_sub_one_ge_le hn hσ1 hind hsubg hiso
        (hYsphere η₀ hη₀) hr₀_pos).trans_eq ?_
    congr 2; dsimp only [r₀]; rw [Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hσ_pos.ne']
  have hchain := bernstein_chaining_bounded_additive_sup_tail_lt_of_base_tail hYbdd
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ by norm_num)
    (fun x _ ↦ by simp [d₂]) (fun x _ y _ ↦ by simp only [d₂, euclideanDist_comm])
    (fun x _ y _ z _ ↦ by
      dsimp only [d₂]; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (euclideanDist_triangle d x y z) hc₀_pos.le)
    hfin₁ hfin₂ (fun ω ↦ (continuous_empCovSqrtNorm Z ω).sub continuous_const)
    hX_bern hη₀ (Δ₁ := 0) (fun _ _ ↦ le_rfl) hΔ₂ hbase_tail hu
  have hγ₁ : gammaFunctional 1 Y (fun _ _ ↦ (0 : ℝ)) = 0 := by
    simpa using gammaFunctional_const_mul (p := 1) (T := Y) (d := fun _ _ ↦ (0 : ℝ)) (c := 0) le_rfl
  have hγ₂ : gammaFunctional 2 Y d₂ ≤
      c₀ * (200000000 * gaussianAbsWidth d Y) := by
    rw [show gammaFunctional 2 Y d₂ = c₀ * gammaFunctional 2 Y (euclideanDist d) from
      gammaFunctional_const_mul hc₀_pos.le]
    exact mul_le_mul_of_nonneg_left
      (gammaFunctional_two_le_gaussianAbsWidth ⟨η₀, hη₀⟩ hYbdd) hc₀_pos.le
  have hsqrt_un : Real.sqrt u / Real.sqrt n = Real.sqrt (u / (n : ℝ)) :=
    (Real.sqrt_div hu.le (n : ℝ)).symm
  have hr₀_le : r₀ ≤ 23 * σ ^ 2 * Real.sqrt (u / (n : ℝ)) := by
    have h520 : Real.sqrt 520 ≤ 23 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have heq : r₀ = Real.sqrt 520 * σ ^ 2 * Real.sqrt (u / (n : ℝ)) := by
      dsimp only [r₀]
      rw [show 520 * σ ^ 4 * u / (n : ℝ) = (520 * (σ ^ 2) ^ 2) * (u / (n : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg σ)]
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right h520
      (mul_nonneg (sq_nonneg σ) (Real.sqrt_nonneg (u / (n : ℝ))))
    linarith [show Real.sqrt 520 * (σ ^ 2 * Real.sqrt (u / (n : ℝ))) =
        Real.sqrt 520 * σ ^ 2 * Real.sqrt (u / (n : ℝ)) by ring,
      show 23 * (σ ^ 2 * Real.sqrt (u / (n : ℝ))) =
        23 * σ ^ 2 * Real.sqrt (u / (n : ℝ)) by ring]
  have hthresh :
      r₀ + 128 * (gammaFunctional 1 Y (fun _ _ ↦ 0) + gammaFunctional 2 Y d₂) +
          2 * (u * 0 + Real.sqrt u * (2 * c₀)) ≤
        (6600000000000 : ℝ) * σ ^ 2 *
          (gaussianAbsWidth d Y / Real.sqrt n + Real.sqrt (u / (n : ℝ))) := by
    rw [hγ₁, zero_add]
    have hterm1 : 128 * gammaFunctional 2 Y d₂ ≤
        6600000000000 * σ ^ 2 * (gaussianAbsWidth d Y / Real.sqrt n) := by
      have h1 : 128 * (c₀ * (200000000 * gaussianAbsWidth d Y)) =
          6579200000000 * σ ^ 2 * (gaussianAbsWidth d Y / Real.sqrt n) := by
        dsimp only [c₀]; ring
      have hW_nn : 0 ≤ gaussianAbsWidth d Y := gaussianAbsWidth_nonneg d Y
      nlinarith [hγ₂, h1, show (0 : ℝ) ≤ σ ^ 2 * (gaussianAbsWidth d Y / Real.sqrt n) by positivity]
    have hterm2 : 2 * (u * 0 + Real.sqrt u * (2 * c₀)) =
        1028 * σ ^ 2 * Real.sqrt (u / (n : ℝ)) := by
      dsimp only [c₀]; rw [← hsqrt_un]; ring
    have h23 : r₀ + 1028 * σ ^ 2 * Real.sqrt (u / (n : ℝ)) ≤
        6600000000000 * σ ^ 2 * Real.sqrt (u / (n : ℝ)) := by
      nlinarith [hr₀_le, show (0 : ℝ) ≤ σ ^ 2 * Real.sqrt (u / (n : ℝ)) by positivity]
    linarith
  have hsub :
      {ω | (6600000000000 : ℝ) * σ ^ 2 *
            (gaussianAbsWidth d Y / Real.sqrt n + Real.sqrt (u / (n : ℝ))) <
          sSup ((fun η : Fin d → ℝ ↦ |empCovSqrtNorm Z η ω - 1|) '' Y)} ⊆
        {ω | r₀ + 128 * (gammaFunctional 1 Y (fun _ _ ↦ 0) + gammaFunctional 2 Y d₂) +
            2 * (u * 0 + Real.sqrt u * (2 * c₀)) <
          sSup ((fun η : Fin d → ℝ ↦ |empCovSqrtNorm Z η ω - 1|) '' Y)} := fun ω (hω : _ < _) ↦
    lt_of_le_of_lt hthresh hω
  exact (measureReal_mono hsub).trans (hchain.trans_eq (by ring))

/-- **General all-regime Pilanci–Wainwright Sample Covariance Quadratic-Form Deviation**:
for mutually independent isotropic `σ`-sub-Gaussian vectors `Z_1, ..., Z_n` (`1 ≤ n`, `1 ≤ σ`),
any nonempty `Y ⊆ {η : Fin d → ℝ | euclideanDist d η 0 = 1}`, and every `u > 0`, setting
`r := 6600000000000 * σ^2 * (gaussianAbsWidth d Y / √n + √(u / n))`,
`P.real {ω | 2 * r + r^2 < sup_{η ∈ Y} |empCovQuadDev Z η ω|} ≤ 6 * exp (-u)`. -/
theorem subgaussian_empCovQuadDev_sup_tail_lt {n d : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {Z : Fin n → Ω → Fin d → ℝ} (hind : iIndepFun Z P)
    (hsubg : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (Z i ω))
        ⟨(∑ j : Fin d, v j ^ 2) * σ ^ 2, by positivity⟩ P)
    (hiso : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      ∫ ω, (dotProduct v (Z i ω)) ^ 2 ∂P = ∑ j : Fin d, v j ^ 2)
    {Y : Set (Fin d → ℝ)} (hYne : Y.Nonempty) (hYsphere : ∀ η ∈ Y, euclideanDist d η 0 = 1)
    {u : ℝ} (hu : 0 < u) :
    let r : ℝ := (6600000000000 : ℝ) * σ ^ 2 *
      (gaussianAbsWidth d Y / Real.sqrt n + Real.sqrt (u / (n : ℝ)))
    P.real {ω | 2 * r + r ^ 2 <
        sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} ≤
      6 * Real.exp (-u) := by
  intro r
  have hYbdd : Bornology.IsBounded Y := isBounded_of_subset_unitSphere hYsphere
  have hsub :
      {ω | 2 * r + r ^ 2 < sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} ⊆
        {ω | r < sSup ((fun η : Fin d → ℝ ↦ |empCovSqrtNorm Z η ω - 1|) '' Y)} := by
    intro ω hω
    by_contra hle
    have hsup_le : sSup ((fun η : Fin d → ℝ ↦ |empCovSqrtNorm Z η ω - 1|) '' Y) ≤ r :=
      le_of_not_gt hle
    have hbdd_n : BddAbove ((fun η : Fin d → ℝ ↦ |empCovSqrtNorm Z η ω - 1|) '' Y) :=
      (hYbdd.isCompact_closure.image
        ((continuous_empCovSqrtNorm Z ω).sub continuous_const).abs).bddAbove.mono
        (Set.image_mono subset_closure)
    have hquad_le : sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y) ≤ 2 * r + r ^ 2 := by
      refine csSup_le (hYne.image _) ?_
      rintro _ ⟨η, hη, rfl⟩
      exact abs_empCovQuadDev_le_of_abs_empCovSqrtNorm_sub_one_le Z (hYsphere η hη) ω
        ((le_csSup hbdd_n ⟨η, hη, rfl⟩).trans hsup_le)
    exact not_lt_of_ge hquad_le hω
  exact (measureReal_mono hsub).trans
    (subgaussian_empCovSqrtNorm_sup_tail_lt hn hσ1 hind hsubg hiso hYne hYsphere hu)

/-- **Pilanci–Wainwright (2015) Proposition 1 (linearized regime, `0 < δ ≤ 1`)**:
for mutually independent isotropic `σ`-sub-Gaussian vectors `Z_1, ..., Z_n` (`1 ≤ n`, `1 ≤ σ`),
any nonempty `Y ⊆ {η : Fin d → ℝ | euclideanDist d η 0 = 1}` with
`gaussianAbsWidth d Y ≤ √n`, and any `0 < δ ≤ 1`,
`P.real {ω | (2 * C + 2 * C^2) * σ^4 * (gaussianAbsWidth d Y / √n) + δ <`
`  sup_{η ∈ Y} |empCovQuadDev Z η ω|} ≤ 6 * exp (-(1 / (36 * C^2)) * n * δ^2 / σ^4)`,
where `C = 6600000000000`. -/
theorem pilanci_wainwright_quadDev_sup_le {n d : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {Z : Fin n → Ω → Fin d → ℝ} (hind : iIndepFun Z P)
    (hsubg : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (Z i ω))
        ⟨(∑ j : Fin d, v j ^ 2) * σ ^ 2, by positivity⟩ P)
    (hiso : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      ∫ ω, (dotProduct v (Z i ω)) ^ 2 ∂P = ∑ j : Fin d, v j ^ 2)
    {Y : Set (Fin d → ℝ)} (hYne : Y.Nonempty) (hYsphere : ∀ η ∈ Y, euclideanDist d η 0 = 1)
    (hW_le : gaussianAbsWidth d Y ≤ Real.sqrt n) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    P.real {ω | (2 * (6600000000000 : ℝ) + 2 * (6600000000000 : ℝ) ^ 2) * σ ^ 4 *
          (gaussianAbsWidth d Y / Real.sqrt n) + δ <
        sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} ≤
      6 * Real.exp (-((1 / (36 * (6600000000000 : ℝ) ^ 2) : ℝ) * (n : ℝ) * δ ^ 2 / σ ^ 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hσ_pos : 0 < σ := by linarith
  set C : ℝ := 6600000000000
  have hC_pos : 0 < C := by positivity
  set u : ℝ := (1 / (36 * C ^ 2)) * (n : ℝ) * δ ^ 2 / σ ^ 4
  have hu_pos : 0 < u := by positivity
  set a : ℝ := C * σ ^ 2 * (gaussianAbsWidth d Y / Real.sqrt n)
  set b : ℝ := C * σ ^ 2 * Real.sqrt (u / (n : ℝ))
  have hb_eq : b = δ / 6 := by
    dsimp only [b, u]
    have hrad : (1 / (36 * C ^ 2)) * (n : ℝ) * δ ^ 2 / σ ^ 4 / (n : ℝ) =
        (δ / (6 * C * σ ^ 2)) ^ 2 := by
      field_simp [hn_pos.ne', hC_pos.ne', hσ_pos.ne']; ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    field_simp [hC_pos.ne', hσ_pos.ne']
  have hW_nn : 0 ≤ gaussianAbsWidth d Y / Real.sqrt n :=
    div_nonneg (gaussianAbsWidth_nonneg d Y) hsn_pos.le
  have hW_le1 : gaussianAbsWidth d Y / Real.sqrt n ≤ 1 :=
    (div_le_one hsn_pos).mpr hW_le
  have ha_sq : 2 * a ^ 2 ≤ 2 * C ^ 2 * σ ^ 4 * (gaussianAbsWidth d Y / Real.sqrt n) := by
    dsimp only [a]
    have hsq : (gaussianAbsWidth d Y / Real.sqrt n) ^ 2 ≤ gaussianAbsWidth d Y / Real.sqrt n := by
      nlinarith
    have hrew : 2 * (C * σ ^ 2 * (gaussianAbsWidth d Y / Real.sqrt n)) ^ 2 =
        2 * C ^ 2 * σ ^ 4 * (gaussianAbsWidth d Y / Real.sqrt n) ^ 2 := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hσ24 : σ ^ 2 ≤ σ ^ 4 := by
    have hσ2 : 1 ≤ σ ^ 2 := by nlinarith
    nlinarith [sq_nonneg σ]
  have ha2 : 2 * a ≤ 2 * C * σ ^ 4 * (gaussianAbsWidth d Y / Real.sqrt n) := by
    dsimp only [a]; nlinarith [hC_pos, hW_nn]
  have hb_comb : 2 * b + 2 * b ^ 2 ≤ δ := by
    rw [hb_eq]; nlinarith
  have h2ab : 2 * (a + b) + (a + b) ^ 2 ≤ 2 * a + 2 * a ^ 2 + (2 * b + 2 * b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have hsub :
      {ω | (2 * C + 2 * C ^ 2) * σ ^ 4 * (gaussianAbsWidth d Y / Real.sqrt n) + δ <
          sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} ⊆
        {ω | 2 * (a + b) + (a + b) ^ 2 <
          sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} := fun ω (hω : _ < _) ↦ by
    have hle : 2 * (a + b) + (a + b) ^ 2 ≤
        (2 * C + 2 * C ^ 2) * σ ^ 4 * (gaussianAbsWidth d Y / Real.sqrt n) + δ := by
      linarith
    exact lt_of_le_of_lt hle hω
  have hmain := subgaussian_empCovQuadDev_sup_tail_lt hn hσ1 hind hsubg hiso hYne hYsphere hu_pos
  have hr_eq : C * σ ^ 2 * (gaussianAbsWidth d Y / Real.sqrt n + Real.sqrt (u / (n : ℝ))) =
      a + b := by dsimp only [a, b]; ring
  dsimp only at hmain
  rw [hr_eq] at hmain
  exact (measureReal_mono hsub).trans hmain

/-- **Pilanci–Wainwright (2015) Proposition 1 (scaled regime `0 < δ ≤ σ^2`)**:
for mutually independent isotropic `σ`-sub-Gaussian vectors `Z_1, ..., Z_n` (`1 ≤ n`, `1 ≤ σ`),
any nonempty `Y ⊆ {η : Fin d → ℝ | euclideanDist d η 0 = 1}` with
`gaussianAbsWidth d Y ≤ √n`, and any `0 < δ ≤ σ^2`,
`P.real {ω | (2 * C + 2 * C^2) * σ^4 * (gaussianAbsWidth d Y / √n) + δ <`
`  sup_{η ∈ Y} |empCovQuadDev Z η ω|} ≤ 6 * exp (-(1 / (36 * C^2)) * n * δ^2 / σ^8)`,
where `C = 6600000000000`. -/
theorem pilanci_wainwright_quadDev_sup_le_of_le_sq {n d : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ1 : 1 ≤ σ)
    {Z : Fin n → Ω → Fin d → ℝ} (hind : iIndepFun Z P)
    (hsubg : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      HasSubgaussianMGF (fun ω ↦ dotProduct v (Z i ω))
        ⟨(∑ j : Fin d, v j ^ 2) * σ ^ 2, by positivity⟩ P)
    (hiso : ∀ i : Fin n, ∀ v : Fin d → ℝ,
      ∫ ω, (dotProduct v (Z i ω)) ^ 2 ∂P = ∑ j : Fin d, v j ^ 2)
    {Y : Set (Fin d → ℝ)} (hYne : Y.Nonempty) (hYsphere : ∀ η ∈ Y, euclideanDist d η 0 = 1)
    (hW_le : gaussianAbsWidth d Y ≤ Real.sqrt n) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ σ ^ 2) :
    P.real {ω | (2 * (6600000000000 : ℝ) + 2 * (6600000000000 : ℝ) ^ 2) * σ ^ 4 *
          (gaussianAbsWidth d Y / Real.sqrt n) + δ <
        sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} ≤
      6 * Real.exp (-((1 / (36 * (6600000000000 : ℝ) ^ 2) : ℝ) * (n : ℝ) * δ ^ 2 / σ ^ 8)) := by
  have hσ_pos : 0 < σ := by linarith
  have hσ2_ge1 : 1 ≤ σ ^ 2 := by nlinarith
  have hδ' : 0 < δ / σ ^ 2 := by positivity
  have hδ'1 : δ / σ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hδ_le
  have hmain := pilanci_wainwright_quadDev_sup_le hn hσ1 hind hsubg hiso hYne hYsphere hW_le
    hδ' hδ'1
  have hsub :
      {ω | (2 * (6600000000000 : ℝ) + 2 * (6600000000000 : ℝ) ^ 2) * σ ^ 4 *
            (gaussianAbsWidth d Y / Real.sqrt n) + δ <
          sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} ⊆
        {ω | (2 * (6600000000000 : ℝ) + 2 * (6600000000000 : ℝ) ^ 2) * σ ^ 4 *
            (gaussianAbsWidth d Y / Real.sqrt n) + δ / σ ^ 2 <
          sSup ((fun η : Fin d → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} := fun ω (hω : _ < _) ↦ by
    change _ < _
    have hle : δ / σ ^ 2 ≤ δ := div_le_self hδ_pos.le hσ2_ge1
    linarith
  refine (measureReal_mono hsub).trans (hmain.trans_eq ?_)
  congr 2; field_simp [hσ_pos.ne']

end MainTheorems

/-! ### 6. Positive Non-Vacuity Witness on `Fin 2 → ℝ` -/

section NonVacuity

private lemma hasSubgaussianMGF_stdGaussian_vec_dot {d : ℕ} (v : Fin d → ℝ) :
    HasSubgaussianMGF (fun g : Fin d → ℝ ↦ dotProduct v g)
      ⟨(∑ j : Fin d, v j ^ 2) * (1 : ℝ) ^ 2, by positivity⟩
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have h := hasSubgaussianMGF_std_gaussian_dot v
  have hdot : (fun g : Fin d → ℝ ↦ dotProduct v g) = fun g ↦ ∑ j : Fin d, g j * v j := by
    ext g; simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc : (⟨∑ j : Fin d, v j ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ : ℝ≥0) =
      ⟨(∑ j : Fin d, v j ^ 2) * (1 : ℝ) ^ 2, by positivity⟩ := by
    apply NNReal.eq; simp
  rw [hdot, ← hc]; exact h

private lemma integral_sq_stdGaussian_vec_dot {d : ℕ} (v : Fin d → ℝ) :
    ∫ g : Fin d → ℝ, (dotProduct v g) ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = ∑ j : Fin d, v j ^ 2 := by
  let γ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hlaw : ∀ j : Fin d, HasLaw (fun g : Fin d → ℝ ↦ g j) (gaussianReal 0 1) γ := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hind : iIndepFun (fun j (g : Fin d → ℝ) ↦ g j) γ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hint (j : Fin d) : Integrable (fun g : Fin d → ℝ ↦ g j) γ :=
    (hasSubgaussianMGF_of_hasLaw_gaussianReal (hlaw j)).integrable
  have hsq (j : Fin d) : Integrable (fun g : Fin d → ℝ ↦ g j ^ 2) γ :=
    ((hasSubgaussianMGF_of_hasLaw_gaussianReal (hlaw j)).memLp 2).integrable_sq
  have hmean (j : Fin d) : ∫ g : Fin d → ℝ, g j ∂γ = 0 :=
    (hasSubgaussianMGF_of_hasLaw_gaussianReal (hlaw j)).integral_eq_zero
  have hvar (j : Fin d) : ∫ g : Fin d → ℝ, g j ^ 2 ∂γ = 1 := by
    have hcomp := (hlaw j).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    have h1 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h1
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, NNReal.coe_one] at h1
    simpa [Function.comp_def] using hcomp.trans h1
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ v i * v j
  have hquad (g : Fin d → ℝ) : (dotProduct v g) ^ 2 = quadForm A (fun j g ↦ g j) g := by
    simp only [dotProduct, quadForm_def, A, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hquad]
  rw [integral_quadForm_eq_sum_diag A hind hint hsq hmean]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := hvar j
  dsimp only [A, Matrix.of_apply]
  rw [hj]; ring

/-- Positive non-vacuity witness on `Fin 2 → ℝ` with standard i.i.d. Gaussian vectors
`Z_0 ~ N(0, I_2)` (`n = 1`, `σ = 1`) and the two-point orthonormal subset `Y = {e_0, e_1}`
of the unit sphere: `gaussianAbsWidth 2 Y > 0` and the quadratic-form deviation tail holds for
all `u > 0`. -/
theorem exists_subgaussian_cov_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 1 → Ω → Fin 2 → ℝ) (Y : Set (Fin 2 → ℝ)),
      iIndepFun Z P ∧ Y.Nonempty ∧ (∀ η ∈ Y, euclideanDist 2 η 0 = 1) ∧
      0 < gaussianAbsWidth 2 Y ∧
      ∀ u > 0,
        let r : ℝ := (6600000000000 : ℝ) * (1 : ℝ) ^ 2 *
          (gaussianAbsWidth 2 Y / Real.sqrt 1 + Real.sqrt (u / (1 : ℝ)))
        P.real {ω | 2 * r + r ^ 2 <
            sSup ((fun η : Fin 2 → ℝ ↦ |empCovQuadDev Z η ω|) '' Y)} ≤
          6 * Real.exp (-u) := by
  let γ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let Z : Fin 1 → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ g ↦ g
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let e₁ : Fin 2 → ℝ := Pi.single 1 1
  let Y : Set (Fin 2 → ℝ) := {e₀, e₁}
  have hind : iIndepFun Z γ2 := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by
        ext i; rw [Fin.eq_zero i]; simp [h0]
      subst hS; simp
    · have hS : S = ∅ := by
        ext i; rw [Fin.eq_zero i]; simp [h0]
      subst hS; simp
  have hYne : Y.Nonempty := ⟨e₀, Or.inl rfl⟩
  have hYsphere : ∀ η ∈ Y, euclideanDist 2 η 0 = 1 := by
    rintro η (rfl | rfl) <;>
      simp [e₀, e₁, euclideanDist_def, Pi.single_apply]
  have hW_pos : 0 < gaussianAbsWidth 2 Y := by
    have hYbdd : Bornology.IsBounded Y := isBounded_of_subset_unitSphere hYsphere
    have hdiam := dist_le_two_mul_gammaFunctional (p := 2) (T := Y) (d := euclideanDist 2)
      (fun x _ y _ ↦ euclideanDist_nonneg 2 x y) (fun x _ y _ ↦ euclideanDist_comm 2 x y)
      (fun x _ y _ z _ ↦ euclideanDist_triangle 2 x y z)
      (by
        have hdist : weightedEuclideanDist (fun _ : Fin 2 ↦ (1 : ℝ)) = euclideanDist 2 := by
          ext x y; exact weightedEuclideanDist_one x y
        simpa [hdist] using ennrealGamma_two_weighted_ne_top_of_isBounded
          (μ := fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hYbdd)
      (Or.inl rfl : e₀ ∈ Y) (Or.inr rfl : e₁ ∈ Y)
    have he01 : 0 < euclideanDist 2 e₀ e₁ := by
      rw [euclideanDist_def, Fin.sum_univ_two]
      simp [e₀, e₁]
    have hle := gammaFunctional_two_le_gaussianAbsWidth hYne hYbdd
    linarith
  refine ⟨Fin 2 → ℝ, inferInstance, γ2, inferInstance, Z, Y, hind, hYne, hYsphere, hW_pos,
    fun u hu ↦ ?_⟩
  simpa only [Nat.cast_one] using
    subgaussian_empCovQuadDev_sup_tail_lt (hn := le_rfl) (hσ1 := le_rfl)
      hind (fun _ v ↦ hasSubgaussianMGF_stdGaussian_vec_dot v)
      (fun _ v ↦ integral_sq_stdGaussian_vec_dot v) hYne hYsphere hu

end NonVacuity

end ProbabilityTheory
