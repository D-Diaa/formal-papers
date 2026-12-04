module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.NonIIDVC
public import PaperLib.Probability.EmpiricalProcess.PointwiseSeparableBousquet
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Local Rademacher Complexity on Finite-Dimensional Balls

Volumetric covering number and truncated empirical $L^2(\hat{P}_x)$ Dudley entropy bounds for
Lipschitz parametric classes over finite-dimensional balls, and Koltchinskii's fixed-point
localization bound for expected Rademacher complexity under heterogeneous independent laws:

- `ProbabilityTheory.coveringNumber_toEmpiricalL2_image_le_of_closedBall`,
  `ProbabilityTheory.absDudleyEntropyIntegral_le_of_covering_pow`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_image_le_of_closedBall`:
  volumetric $L^2(\hat{P}_x)$ covering number bounds, truncated Dudley metric entropy estimates,
  and localized empirical Rademacher complexity bounds over finite-dimensional closed balls.
- `ProbabilityTheory.integral_absEmpiricalRademacherComplexity_image_le_add`,
  `ProbabilityTheory.integral_absEmpiricalRademacherComplexity_image_le_max`:
  Koltchinskii's local expected Rademacher complexity bounds in additive and maximum forms under
  heterogeneous independent coordinate laws `P : κ → Measure α`.
- `ProbabilityTheory.exists_nontrivial_localRademacher_closedBall_witness`,
  `ProbabilityTheory.exists_localRademacher_zero_centering_counterexample`:
  concrete finite-dimensional Rademacher witness and zero-centering sharpness counterexample.

## Main declarations

- `ProbabilityTheory.coveringNumber_toEmpiricalL2_image_le_of_closedBall`,
  `ProbabilityTheory.absDudleyEntropyIntegral_le_of_covering_pow`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_image_le_of_closedBall`.
- `ProbabilityTheory.integral_absEmpiricalRademacherComplexity_image_le_add`,
  `ProbabilityTheory.integral_absEmpiricalRademacherComplexity_image_le_max`.
- `ProbabilityTheory.exists_nontrivial_localRademacher_closedBall_witness`,
  `ProbabilityTheory.exists_localRademacher_zero_centering_counterexample`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

private lemma abs_emp_sub_marginalMean_le_two_mul {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)] {C : ℝ} (hC : 0 ≤ C) {g : α → ℝ}
    (hg : Measurable g) (hbdd : ∀ z, |g z| ≤ C) (x : κ → α) :
    |empiricalExpectation x g - marginalMeanExpectation P g| ≤ 2 * C := by
  have hint : ∀ i, Integrable g (P i) := fun i ↦
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all (P i) fun z ↦ by simpa using hbdd z)
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [hC]
  · have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hpt (i : κ) : |g (x i) - ∫ a, g a ∂(P i)| ≤ 2 * C := by
      have hi : |∫ a, g a ∂(P i)| ≤ C := by
        calc |∫ a, g a ∂(P i)| ≤ ∫ a, |g a| ∂(P i) := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          _ ≤ ∫ _ : α, C ∂(P i) := integral_mono (hint i).abs (integrable_const C) hbdd
          _ = C := by simp
      linarith [abs_sub (g (x i)) (∫ a, g a ∂(P i)), hbdd (x i)]
    rw [empiricalExpectation_def, marginalMeanExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hp)]
    calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, (g (x i) - ∫ a, g a ∂(P i))|
        ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |g (x i) - ∫ a, g a ∂(P i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hp.le)
      _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, 2 * C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) (inv_nonneg.mpr hp.le)
      _ = 2 * C := by simp [hp.ne']


/-! ### 1. Volumetric Covering Numbers and Truncated Dudley Bound on Finite-Dimensional Balls -/

section VolumetricCoveringAndDudley

private lemma coveringNumber_toEmpiricalL2_le_ofReal_of_closedBall {α κ E : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} {θ₀ : E} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hΘ : Θ ⊆ Metric.closedBall θ₀ R) {Φ : E → α → ℝ} {x : κ → α}
    (hlip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, empiricalL2Dist x (Φ θ₁) (Φ θ₂) ≤ L * ‖θ₁ - θ₂‖)
    {S : Set (α → ℝ)} (hS : S ⊆ Φ '' Θ) {ε : ℝ} (hε : 0 < ε) :
    (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S) : ℝ≥0∞) ≤
      ENNReal.ofReal ((1 + 4 * L * R / ε) ^ Module.finrank ℝ E) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · simp
  obtain ⟨θ₁, hθ₁, rfl⟩ := hS hf₀
  have h2ε : Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) := NNReal.coe_injective <| by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hε.le,
      Real.coe_toNNReal _ (half_pos hε).le]; ring
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hcov1 : Metric.IsCover (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' S)
        ({toEmpiricalL2 x (Φ θ₁)} : Set (EmpiricalL2 x)) := by
      refine Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ ⟨f, hf, hEq⟩ ↦ ?_
      subst hEq; obtain ⟨θ, hθ, rfl⟩ := hS hf
      refine Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x (Φ θ₁), Set.mem_singleton _, ?_⟩
      rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal _ (half_pos hε).le]
      have h0 := hlip θ hθ θ₁ hθ₁; rw [zero_mul] at h0; exact h0.trans (half_pos hε).le
    have hle1 : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S) ≤ 1 := by
      calc Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S)
          = Metric.coveringNumber (2 * Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' S) := by rw [h2ε]
        _ ≤ Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' S) :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
        _ ≤ ({toEmpiricalL2 x (Φ θ₁)} : Set (EmpiricalL2 x)).encard :=
            Metric.IsCover.externalCoveringNumber_le_encard hcov1
        _ = 1 := Set.encard_singleton _
    exact (ENat.toENNReal_le.mpr hle1).trans (by simp)
  · let η : ℝ := (ε / 2) / L
    have hη_pos : 0 < η := div_pos (half_pos hε) hL_pos
    have hη_nn : Real.toNNReal η ≠ 0 := (Real.toNNReal_pos.mpr hη_pos).ne'
    have hΘ_nn : Θ ⊆ Metric.closedBall θ₀ (Real.toNNReal R) := by
      simpa [Real.coe_toNNReal R hR] using hΘ
    obtain ⟨N_E, hN_sub, hN_cov, hN_card⟩ :=
      TauCeti.exists_finset_isCover_of_subset_closedBall hη_nn hΘ_nn
    have hcov_img : Metric.IsCover (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' S)
        ((N_E.image (fun θ ↦ toEmpiricalL2 x (Φ θ)) : Finset (EmpiricalL2 x)) :
          Set (EmpiricalL2 x)) := by
      refine Metric.isCover_iff_subset_iUnion_closedBall.mpr fun _ ⟨f, hf, hEq⟩ ↦ ?_
      subst hEq; obtain ⟨θ, hθ, rfl⟩ := hS hf
      obtain ⟨c, hc_mem, hθc⟩ := Set.mem_iUnion₂.mp (hN_cov.subset_iUnion_closedBall hθ)
      refine Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x (Φ c),
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc_mem)), ?_⟩
      rw [Metric.mem_closedBall, dist_toEmpiricalL2, Real.coe_toNNReal _ (half_pos hε).le]
      have hdist_c : ‖θ - c‖ ≤ η := by
        have h1 := Metric.mem_closedBall.mp hθc
        rwa [dist_eq_norm, Real.coe_toNNReal η hη_pos.le] at h1
      calc empiricalL2Dist x (Φ θ) (Φ c)
          ≤ L * ‖θ - c‖ := hlip θ hθ c (hN_sub hc_mem)
        _ ≤ L * η := mul_le_mul_of_nonneg_left hdist_c hL_pos.le
        _ = ε / 2 := by dsimp only [η]; exact mul_div_cancel₀ _ hL_pos.ne'
    have hcard_eq : (1 + 2 * (Real.toNNReal R : ℝ) / (Real.toNNReal η : ℝ)) ^ Module.finrank ℝ E =
        (1 + 4 * L * R / ε) ^ Module.finrank ℝ E := by
      rw [Real.coe_toNNReal R hR, Real.coe_toNNReal η hη_pos.le]; dsimp only [η]
      congr 1; field_simp [hL_pos.ne', hε.ne']; ring
    have hle_card : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S) ≤
        (N_E.card : ℕ∞) := by
      calc Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S)
          = Metric.coveringNumber (2 * Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' S) := by rw [h2ε]
        _ ≤ Metric.externalCoveringNumber (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' S) :=
            Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
        _ ≤ ((N_E.image (fun θ ↦ toEmpiricalL2 x (Φ θ)) : Finset (EmpiricalL2 x)) :
              Set (EmpiricalL2 x)).encard :=
            Metric.IsCover.externalCoveringNumber_le_encard hcov_img
        _ ≤ (N_E.card : ℕ∞) := by
            rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast Finset.card_image_le
    calc (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S) : ℝ≥0∞)
        ≤ (N_E.card : ℝ≥0∞) := by simpa using ENat.toENNReal_le.mpr hle_card
      _ = ENNReal.ofReal (N_E.card : ℝ) := (ENNReal.ofReal_natCast N_E.card).symm
      _ ≤ ENNReal.ofReal ((1 + 4 * L * R / ε) ^ Module.finrank ℝ E) :=
          ENNReal.ofReal_le_ofReal (hN_card.trans_eq hcard_eq)

/-- Volumetric covering number bound for subsets of a finite-dimensional Lipschitz parametric
image in the empirical $L^2(\hat{P}_x)$ pseudometric. -/
theorem coveringNumber_toEmpiricalL2_image_le_of_closedBall {α κ E : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} {θ₀ : E} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hΘ : Θ ⊆ Metric.closedBall θ₀ R) {Φ : E → α → ℝ} {x : κ → α}
    (hlip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, empiricalL2Dist x (Φ θ₁) (Φ θ₂) ≤ L * ‖θ₁ - θ₂‖)
    {S : Set (α → ℝ)} (hS : S ⊆ Φ '' Θ) {ε : ℝ} (hε : 0 < ε) :
    ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S)).toNat : ℝ) ≤
      (1 + 4 * L * R / ε) ^ Module.finrank ℝ E := by
  have hle := coveringNumber_toEmpiricalL2_le_ofReal_of_closedBall hR hL hΘ hlip hS hε
  have hne : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' S) ≠ ⊤ :=
    fun htop ↦ by simp [htop] at hle
  rw [← ENat.natCast_toNat hne, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma integral_rpow_neg_quarter_Ioc {D : ℝ} (hD : 0 < D) :
    ∫ ε in Set.Ioc 0 D, ε ^ (-(1 / 4 : ℝ)) = (4 / 3 : ℝ) * D ^ (3 / 4 : ℝ) := by
  rw [← intervalIntegral.integral_of_le hD.le,
    integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 4 : ℝ)))]
  have h0 : (0 : ℝ) ^ (-(1 / 4 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
  rw [h0, sub_zero]; norm_num; ring

/-- Analytic upper bound for the two-sided Dudley metric entropy integral when internal covering
numbers satisfy a power-law bound $N(\varepsilon, A) \le (M_0 / \varepsilon)^d$. -/
theorem absDudleyEntropyIntegral_le_of_covering_pow {T : Type*} [PseudoMetricSpace T]
    {A : Set T} (hA : A.Nonempty) {D M₀ : ℝ} (hD : 0 < D) (hM₀ : D ≤ M₀) {d : ℕ} (hd : 1 ≤ d)
    (hcov : ∀ ε ∈ Set.Ioc 0 D,
      (Metric.coveringNumber (Real.toNNReal ε) A : ℝ≥0∞) ≤ ENNReal.ofReal ((M₀ / ε) ^ d)) :
    absDudleyEntropyIntegral D A ≤
      3 * √(d : ℝ) * D * √(1 + Real.log (2 * M₀ / D)) := by
  let M : ℝ := 2 * M₀
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hMD : 2 ≤ M / D := (le_div_iff₀ hD).mpr (by dsimp only [M]; linarith)
  have hlog_MD : 0 ≤ Real.log (M / D) := Real.log_nonneg (by linarith)
  have hcov_ne_top : ∀ ε ∈ Set.Ioc 0 D, Metric.coveringNumber (Real.toNNReal ε) A ≠ ⊤ :=
    fun ε hε htop ↦ by have h := hcov ε hε; simp [htop] at h
  have hcov_nat_ge : ∀ ε ∈ Set.Ioc 0 D, 1 ≤ (Metric.coveringNumber (Real.toNNReal ε) A).toNat :=
    fun ε hε ↦ Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
      (Metric.coveringNumber_pos_iff.mpr hA).ne'
        ((ENat.natCast_toNat (hcov_ne_top ε hε)).symm.trans (by simp [h0])))
  have hpt : ∀ ε ∈ Set.Ioc 0 D,
      √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))) ≤
        √(d : ℝ) * (√(Real.log (M / D)) + (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ))) := by
    intro ε hε
    have hnat_le : ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) ≤ (M₀ / ε) ^ d := by
      have hM₀_nn : 0 ≤ M₀ := hD.le.trans hM₀
      have h1 := hcov ε hε
      rw [← ENat.natCast_toNat (hcov_ne_top ε hε), ENat.toENNReal_coe,
        ← ENNReal.ofReal_natCast] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (div_nonneg hM₀_nn hε.1.le) d)).mp h1
    have h2_le : 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) ≤ (M / ε) ^ d := by
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by simpa using pow_le_pow_right₀ one_le_two hd
      calc 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)
          ≤ 2 * (M₀ / ε) ^ d := mul_le_mul_of_nonneg_left hnat_le zero_le_two
        _ ≤ (2 : ℝ) ^ d * (M₀ / ε) ^ d :=
            mul_le_mul_of_nonneg_right hpow2 (pow_nonneg (div_nonneg (hD.le.trans hM₀) hε.1.le) d)
        _ = (M / ε) ^ d := by dsimp only [M]; rw [← mul_pow, mul_div_assoc]
    have hlog_le : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
        (d : ℝ) * Real.log (M / ε) := by
      have hpos_lhs : 0 < 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) := by
        have : (1 : ℝ) ≤ (Metric.coveringNumber (Real.toNNReal ε) A).toNat :=
          by exact_mod_cast hcov_nat_ge ε hε
        linarith
      exact (Real.log_le_log hpos_lhs h2_le).trans_eq (Real.log_pow _ _)
    have hsplit : Real.log (M / ε) = Real.log (M / D) + Real.log (D / ε) := by
      rw [← Real.log_mul (by positivity) (div_pos hD hε.1).ne']
      congr 1; field_simp [hD.ne', hε.1.ne']
    have hlog_Du : Real.log (D / ε) ≤ 2 * (D / ε) ^ (1 / 2 : ℝ) := by
      have hpow_pos : 0 < (D / ε) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos hD hε.1) _
      have hlog_half : Real.log (D / ε) = 2 * Real.log ((D / ε) ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow (div_pos hD hε.1)]; ring
      rw [hlog_half]; linarith [Real.log_le_sub_one_of_pos hpow_pos]
    have hsqrt_Du : √(Real.log (D / ε)) ≤ (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)) := by
      calc √(Real.log (D / ε))
          ≤ √(2 * (D / ε) ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt hlog_Du
        _ = √2 * √((D / ε) ^ (1 / 2 : ℝ)) := Real.sqrt_mul zero_le_two _
        _ = (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow ((D / ε) ^ (1 / 2 : ℝ)),
              ← Real.rpow_mul (div_nonneg hD.le hε.1.le),
              Real.div_rpow hD.le hε.1.le, Real.rpow_neg hε.1.le, div_eq_mul_inv]
            norm_num; ring
    have hlog_Du_nn : 0 ≤ Real.log (D / ε) := Real.log_nonneg ((one_le_div hε.1).mpr hε.2)
    have hsqrt_add : √(Real.log (M / D) + Real.log (D / ε)) ≤
        √(Real.log (M / D)) + √(Real.log (D / ε)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hlog_MD, Real.sq_sqrt hlog_Du_nn,
        Real.sqrt_nonneg (Real.log (M / D)), Real.sqrt_nonneg (Real.log (D / ε))]
    have hsqrt_sum : √(Real.log (M / ε)) ≤
        √(Real.log (M / D)) + (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)) := by
      rw [hsplit]; exact hsqrt_add.trans (add_le_add le_rfl hsqrt_Du)
    calc √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)))
        ≤ √((d : ℝ) * Real.log (M / ε)) := Real.sqrt_le_sqrt hlog_le
      _ = √(d : ℝ) * √(Real.log (M / ε)) := Real.sqrt_mul (Nat.cast_nonneg d) _
      _ ≤ √(d : ℝ) * (√(Real.log (M / D)) + (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg _)
  have hint_rpow : IntegrableOn (fun ε : ℝ ↦ ε ^ (-(1 / 4 : ℝ))) (Set.Ioc 0 D) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 4 : ℝ)))
  have hint_rhs : IntegrableOn
      (fun ε : ℝ ↦ √(d : ℝ) * (√(Real.log (M / D)) +
        (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)))) (Set.Ioc 0 D) :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hint_rpow.const_mul _)).const_mul _
  have hint_lhs : IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))))
      (Set.Ioc 0 D) := by
    refine hint_rhs.mono' ?_ ?_
    · have hanti : Antitone (fun u : Set.Ioc 0 D ↦
          √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u.1) A).toNat : ℝ)))) :=
        fun a b hab ↦ by
          have hpos_b :
              (0 : ℝ) < 2 * ((Metric.coveringNumber (Real.toNNReal b.1) A).toNat : ℝ) := by
            have : (1 : ℝ) ≤ (Metric.coveringNumber (Real.toNNReal b.1) A).toNat := by
              exact_mod_cast hcov_nat_ge b.1 b.2
            linarith
          have hnat_mono : ((Metric.coveringNumber (Real.toNNReal b.1) A).toNat : ℝ) ≤
              ((Metric.coveringNumber (Real.toNNReal a.1) A).toNat : ℝ) := by
            exact_mod_cast ENat.toNat_le_toNat
              (Metric.coveringNumber_anti (Real.toNNReal_mono hab)) (hcov_ne_top a.1 a.2)
          exact Real.sqrt_le_sqrt (Real.log_le_log hpos_b
            (mul_le_mul_of_nonneg_left hnat_mono zero_le_two))
      have hm_ext : Measurable (Function.extend (Subtype.val : Set.Ioc 0 D → ℝ)
          (fun u : Set.Ioc 0 D ↦
            √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u.1) A).toNat : ℝ))))
          (fun _ ↦ (0 : ℝ))) :=
        (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
          hanti.measurable measurable_const
      refine hm_ext.aestronglyMeasurable.congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun ε hε ↦ Subtype.val_injective.extend_apply _ _ ⟨ε, hε⟩
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun ε hε ↦ (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hpt ε hε)
  have hint_le : absDudleyEntropyIntegral D A ≤
      ∫ ε in Set.Ioc 0 D, √(d : ℝ) * (√(Real.log (M / D)) +
        (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ))) :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
  have hint_eval :
      (∫ ε in Set.Ioc 0 D, √(d : ℝ) * (√(Real.log (M / D)) +
        (√2 * D ^ (1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)))) =
        √(d : ℝ) * D * (√(Real.log (2 * M₀ / D)) + 4 * √2 / 3) := by
    rw [integral_const_mul, integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint_rpow.const_mul _), setIntegral_const, Real.volume_real_Ioc_of_le hD.le, sub_zero,
      smul_eq_mul, integral_const_mul, integral_rpow_neg_quarter_Ioc hD]
    have hD_pow : D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ) = D := by rw [← Real.rpow_add hD]; norm_num
    calc √(d : ℝ) * (D * √(Real.log (M / D)) +
          √2 * D ^ (1 / 4 : ℝ) * ((4 / 3 : ℝ) * D ^ (3 / 4 : ℝ)))
        = √(d : ℝ) * (D * √(Real.log (2 * M₀ / D)) +
            (4 * √2 / 3) * (D ^ (1 / 4 : ℝ) * D ^ (3 / 4 : ℝ))) := by dsimp only [M]; ring
      _ = √(d : ℝ) * D * (√(Real.log (2 * M₀ / D)) + 4 * √2 / 3) := by rw [hD_pow]; ring
  have hconst : √(Real.log (2 * M₀ / D)) + 4 * √2 / 3 ≤
      3 * √(1 + Real.log (2 * M₀ / D)) := by
    have ha : 0 ≤ Real.log (2 * M₀ / D) := hlog_MD
    have h42 : 4 * √2 / 3 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hsq : (√(Real.log (2 * M₀ / D)) + 2) ^ 2 ≤ (3 * √(1 + Real.log (2 * M₀ / D))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [Real.sq_sqrt ha, sq_nonneg (√(Real.log (2 * M₀ / D)) - 2)]
    linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]
  exact hint_le.trans (hint_eval.trans_le (by
    have hmul := mul_le_mul_of_nonneg_left hconst (mul_nonneg (Real.sqrt_nonneg d) hD.le)
    linarith))

private lemma abs_eval_sub_le_sqrt_card_mul_empiricalL2Dist {α κ : Type*} [Fintype κ]
    (x : κ → α) (f g : α → ℝ) (i : κ) :
    |f (x i) - g (x i)| ≤ √(Fintype.card κ : ℝ) * empiricalL2Dist x f g := by
  have hsq : (f (x i) - g (x i)) ^ 2 ≤ (Fintype.card κ : ℝ) * empiricalL2Dist x f g ^ 2 := by
    rw [empiricalL2Dist_sq, empiricalExpectation_def]
    have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    exact Finset.single_le_sum (f := fun j ↦ (f (x j) - g (x j)) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc |f (x i) - g (x i)| = √((f (x i) - g (x i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((Fintype.card κ : ℝ) * empiricalL2Dist x f g ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(Fintype.card κ : ℝ) * empiricalL2Dist x f g := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (empiricalL2Dist_nonneg x f g)]

private lemma absEmpiricalRademacherComplexity_image_eq_of_sample_approx {α κ E : Type*}
    [Fintype κ] {Θ₀ Θ : Set E} (hsub : Θ₀ ⊆ Θ) {θ₀ : E} (hθ₀ : θ₀ ∈ Θ₀)
    {Φ : E → α → ℝ} (hΦ₀ : Φ θ₀ = 0) (x : κ → α)
    (happrox : ∀ θ ∈ Θ, ∃ u : ℕ → E, (∀ k, u k ∈ Θ₀) ∧
      ∀ i : κ, Tendsto (fun k ↦ Φ (u k) (x i)) atTop (𝓝 (Φ θ (x i)))) :
    absEmpiricalRademacherComplexity (Φ '' Θ) x =
      absEmpiricalRademacherComplexity (Φ '' Θ₀) x := by
  classical
  rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  let rad : (α → ℝ) → ℝ := fun f ↦
    |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|
  have hlim_of : ∀ θ ∈ Θ, ∃ u : ℕ → E, (∀ k, u k ∈ Θ₀) ∧
      Tendsto (fun k ↦ rad (Φ (u k))) atTop (𝓝 (rad (Φ θ))) := fun θ hθ ↦ by
    obtain ⟨u, hu_mem, hu_tend⟩ := happrox θ hθ
    exact ⟨u, hu_mem, ((tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_const_nhds.mul (hu_tend i))).abs)⟩
  have hle_right : sSup (rad '' (Φ '' Θ₀)) ≤ sSup (rad '' (Φ '' Θ)) := by
    by_cases hb : BddAbove (rad '' (Φ '' Θ))
    · refine csSup_le (Set.Nonempty.image _ ⟨0, θ₀, hθ₀, hΦ₀⟩) fun _ ⟨f, hf, hEq⟩ ↦ ?_
      exact hEq ▸ le_csSup hb (Set.mem_image_of_mem rad (Set.image_mono hsub hf))
    · rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove]
      rintro ⟨M, hM⟩; refine hb ⟨M, ?_⟩
      rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      obtain ⟨u, hu_mem, hlim⟩ := hlim_of θ hθ
      exact le_of_tendsto hlim (Eventually.of_forall fun k ↦
        hM ⟨Φ (u k), ⟨u k, hu_mem k, rfl⟩, rfl⟩)
  refine le_antisymm ?_ hle_right
  by_cases hb₀ : BddAbove (rad '' (Φ '' Θ₀))
  · refine csSup_le (Set.Nonempty.image _ ⟨0, θ₀, hsub hθ₀, hΦ₀⟩) ?_
    rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    obtain ⟨u, hu_mem, hlim⟩ := hlim_of θ hθ
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦
      le_csSup hb₀ ⟨Φ (u k), ⟨u k, hu_mem k, rfl⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hb₀,
      Real.sSup_of_not_bddAbove fun hb ↦ hb₀ (hb.mono (Set.image_mono (Set.image_mono hsub)))]

/-- Truncated empirical $L^2(\hat{P}_x)$ Dudley entropy bound for a Lipschitz parametric class
over a finite-dimensional closed ball containing a centered anchor $\Phi(\theta_0) = 0$. -/
theorem absEmpiricalRademacherComplexity_image_le_of_closedBall {α κ E : Type*} [Fintype κ]
    [Nonempty κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Θ : Set E} {θ₀ : E} {R L D : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hD : 0 < D)
    (hΘ : Θ ⊆ Metric.closedBall θ₀ R) (hθ₀ : θ₀ ∈ Θ) {Φ : E → α → ℝ} (hΦ₀ : Φ θ₀ = 0)
    (x : κ → α)
    (hlip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, empiricalL2Dist x (Φ θ₁) (Φ θ₂) ≤ L * ‖θ₁ - θ₂‖)
    (hrad : ∀ θ ∈ Θ, empiricalL2Dist x (Φ θ) 0 ≤ D / 2) :
    absEmpiricalRademacherComplexity (Φ '' Θ) x ≤
      36 * D * √((max (Module.finrank ℝ E) 1 : ℕ) *
        (1 + Real.log ((8 * L * R + 2 * D) / D)) / (Fintype.card κ : ℝ)) := by
  classical
  have hN_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_ge : 1 ≤ 1 + Real.log ((8 * L * R + 2 * D) / D) := by
    have hge2 : 2 ≤ (8 * L * R + 2 * D) / D := (le_div_iff₀ hD).mpr (by nlinarith)
    linarith [Real.log_nonneg (by linarith : 1 ≤ (8 * L * R + 2 * D) / D)]
  have hlog_nn : 0 ≤ 1 + Real.log ((8 * L * R + 2 * D) / D) := by linarith
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd0 | hd_pos
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have himg : Φ '' Θ = {(0 : α → ℝ)} := by
      ext f; simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨θ₀, hθ₀, hΦ₀.trans h.symm⟩⟩
      rintro ⟨θ, _, rfl⟩; rw [Subsingleton.elim θ θ₀, hΦ₀]
    rw [himg, absEmpiricalRademacherComplexity_eq_union_neg]
    have h0set : ({(0 : α → ℝ)} : Set (α → ℝ)) ∪ (-·) '' {(0 : α → ℝ)} = {(0 : α → ℝ)} := by
      ext f; simp
    rw [h0set, empiricalRademacherComplexity_singleton]
    positivity
  · let d : ℕ := Module.finrank ℝ E
    have hd_max : max d 1 = d := max_eq_left hd_pos
    obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense Θ
    let Θ₀ : Set E := insert θ₀ (Subtype.val '' D₀)
    have hΘ₀_sub : Θ₀ ⊆ Θ := Set.insert_subset hθ₀ (by rintro _ ⟨⟨θ, hθ⟩, _, rfl⟩; exact hθ)
    have hΘ₀_cnt : Θ₀.Countable := (hD₀_cnt.image _).insert θ₀
    obtain ⟨g, hg_eq⟩ := hΘ₀_cnt.exists_eq_range ⟨θ₀, Set.mem_insert θ₀ _⟩
    let g' : ℕ → E := fun k ↦ Nat.casesOn k θ₀ g
    have hg'_mem : ∀ k, g' k ∈ Θ := fun k ↦ by
      cases k with | zero => exact hθ₀ | succ m => exact hΘ₀_sub (hg_eq ▸ Set.mem_range_self m)
    let S : ℕ → Finset (α → ℝ) := fun m ↦ (Finset.range (m + 1)).image (fun k ↦ Φ (g' k))
    have hS0 : ∀ m, (0 : α → ℝ) ∈ S m := fun m ↦
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), by simp [g', hΦ₀]⟩
    have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ Φ '' Θ := fun m ↦ by
      rintro _ hf; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
      exact ⟨g' k, hg'_mem k, rfl⟩
    have hS_bound : ∀ m, absEmpiricalRademacherComplexity (S m : Set (α → ℝ)) x ≤
        36 * D * √((max d 1 : ℕ) *
          (1 + Real.log ((8 * L * R + 2 * D) / D)) / (Fintype.card κ : ℝ)) := by
      intro m
      have hdiam : ∀ f ∈ S m, ∀ h ∈ S m, empiricalL2Dist x f h ≤ D := by
        intro f hf h hh
        obtain ⟨θ₁, hθ₁, rfl⟩ := hS_sub m (Finset.mem_coe.mpr hf)
        obtain ⟨θ₂, hθ₂, rfl⟩ := hS_sub m (Finset.mem_coe.mpr hh)
        calc empiricalL2Dist x (Φ θ₁) (Φ θ₂)
            ≤ empiricalL2Dist x (Φ θ₁) 0 + empiricalL2Dist x 0 (Φ θ₂) :=
              empiricalL2Dist_triangle x _ 0 _
          _ = empiricalL2Dist x (Φ θ₁) 0 + empiricalL2Dist x (Φ θ₂) 0 := by
              rw [empiricalL2Dist_comm x 0 (Φ θ₂)]
          _ ≤ D / 2 + D / 2 := add_le_add (hrad θ₁ hθ₁) (hrad θ₂ hθ₂)
          _ = D := add_halves D
      have hch := absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x (hS0 m)
        hD.le hdiam
      let M₀ : ℝ := 4 * L * R + D
      have hM₀_ge : D ≤ M₀ := by dsimp only [M₀]; nlinarith
      have hcov_pow : ∀ ε ∈ Set.Ioc 0 D,
          (Metric.coveringNumber (Real.toNNReal ε)
            (toEmpiricalL2 x '' (S m : Set (α → ℝ))) : ℝ≥0∞) ≤
            ENNReal.ofReal ((M₀ / ε) ^ d) := fun ε hε ↦ by
        refine (coveringNumber_toEmpiricalL2_le_ofReal_of_closedBall hR hL hΘ hlip
          (hS_sub m) hε.1).trans (ENNReal.ofReal_le_ofReal ?_)
        refine pow_le_pow_left₀ (add_nonneg zero_le_one
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hR) hε.1.le)) ?_ d
        rw [le_div_iff₀ hε.1, add_mul, div_mul_cancel₀ _ hε.1.ne', one_mul]
        dsimp only [M₀]; linarith [hε.2]
      have hdud := absDudleyEntropyIntegral_le_of_covering_pow
        (A := toEmpiricalL2 x '' (S m : Set (α → ℝ)))
        ⟨toEmpiricalL2 x 0, Set.mem_image_of_mem _ (Finset.mem_coe.mpr (hS0 m))⟩
        hD hM₀_ge hd_pos hcov_pow
      rw [show 2 * M₀ / D = (8 * L * R + 2 * D) / D by dsimp only [M₀]; ring] at hdud
      have hnum_nn : 0 ≤ (max d 1 : ℕ) * (1 + Real.log ((8 * L * R + 2 * D) / D)) :=
        mul_nonneg (Nat.cast_nonneg _) hlog_nn
      rw [hd_max] at hnum_nn ⊢
      calc absEmpiricalRademacherComplexity (S m : Set (α → ℝ)) x
          ≤ 12 / √(Fintype.card κ : ℝ) *
              absDudleyEntropyIntegral D (toEmpiricalL2 x '' (S m : Set (α → ℝ))) := hch
        _ ≤ 12 / √(Fintype.card κ : ℝ) *
              (3 * √(d : ℝ) * D * √(1 + Real.log ((8 * L * R + 2 * D) / D))) :=
            mul_le_mul_of_nonneg_left hdud (by positivity)
        _ = 36 * D * √((d : ℝ) *
              (1 + Real.log ((8 * L * R + 2 * D) / D)) / (Fintype.card κ : ℝ)) := by
            rw [Real.sqrt_div hnum_nn, Real.sqrt_mul (Nat.cast_nonneg d)]; ring
    have hcont_eval : ∀ i : κ, Continuous (fun θ : Θ ↦ Φ θ.1 (x i)) := fun i ↦ by
      refine Metric.continuous_iff.mpr fun θ ε hε ↦ ?_
      let C_lip : ℝ := √(Fintype.card κ : ℝ) * L + 1
      refine ⟨ε / C_lip, div_pos hε (by positivity), fun θ' hdist ↦ ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm] at hdist; rw [Real.dist_eq]
      have h1 := abs_eval_sub_le_sqrt_card_mul_empiricalL2Dist x (Φ θ'.1) (Φ θ.1) i
      have h2 := hlip θ'.1 θ'.2 θ.1 θ.2
      calc |Φ θ'.1 (x i) - Φ θ.1 (x i)|
          ≤ √(Fintype.card κ : ℝ) * (L * ‖θ'.1 - θ.1‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
        _ < C_lip * (ε / C_lip) := by
            have hle : √(Fintype.card κ : ℝ) * L * ‖θ'.1 - θ.1‖ ≤ C_lip * ‖θ'.1 - θ.1‖ :=
              mul_le_mul_of_nonneg_right (by dsimp only [C_lip]; linarith) (norm_nonneg _)
            calc √(Fintype.card κ : ℝ) * (L * ‖θ'.1 - θ.1‖) =
                  √(Fintype.card κ : ℝ) * L * ‖θ'.1 - θ.1‖ := by ring
              _ ≤ C_lip * ‖θ'.1 - θ.1‖ := hle
              _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    have happrox_Θ : ∀ θ ∈ Θ, ∃ u : ℕ → ℕ, ∀ i : κ,
        Tendsto (fun m ↦ Φ (g' (u m)) (x i)) atTop (𝓝 (Φ θ (x i))) := by
      intro θ hθ
      obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp (hD₀_dense ⟨θ, hθ⟩)
      have hv_idx : ∀ m : ℕ, ∃ k : ℕ, g' k = (v m).1 := fun m ↦ by
        have hmem : (v m).1 ∈ Θ₀ := Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hv_mem m))
        rw [hg_eq] at hmem; obtain ⟨k, hk⟩ := hmem; exact ⟨k + 1, hk⟩
      choose u hu using hv_idx
      refine ⟨u, fun i ↦ ?_⟩
      have hlim : Tendsto (fun m ↦ Φ (v m).1 (x i)) atTop (𝓝 (Φ θ (x i))) :=
        (hcont_eval i).continuousAt.tendsto.comp hv_tend
      simpa only [← hu] using hlim
    have hg'_mem0 : ∀ k, g' k ∈ Θ₀ := fun k ↦ by
      cases k with
      | zero => exact Set.mem_insert θ₀ _
      | succ r => exact hg_eq ▸ Set.mem_range_self r
    rw [absEmpiricalRademacherComplexity_image_eq_of_sample_approx hΘ₀_sub
      (Set.mem_insert θ₀ _) hΦ₀ x fun θ hθ ↦ by
        obtain ⟨u, hu⟩ := happrox_Θ θ hθ
        exact ⟨fun m ↦ g' (u m), fun m ↦ hg'_mem0 (u m), hu⟩]
    have hS_sub0 : ∀ m, (S m : Set (α → ℝ)) ⊆ Φ '' Θ₀ := fun m _ hf ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
      exact ⟨g' k, hg'_mem0 k, rfl⟩
    have hpt_bdd : ∀ θ ∈ Θ, ∀ i : κ, |Φ θ (x i)| ≤ √(Fintype.card κ : ℝ) * (D / 2) :=
      fun θ hθ i ↦ by
        have h1 := abs_eval_sub_le_sqrt_card_mul_empiricalL2Dist x (Φ θ) 0 i
        simpa using h1.trans (mul_le_mul_of_nonneg_left (hrad θ hθ) (Real.sqrt_nonneg _))
    let rad_sSup : (κ → ℤˣ) → Set (α → ℝ) → ℝ := fun ε ℱ ↦
      sSup ((fun f ↦ |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ)
    have hrad_bdd : ∀ (ε : κ → ℤˣ), ∀ f ∈ Φ '' Θ,
        |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)| ≤
          √(Fintype.card κ : ℝ) * (D / 2) := by
      rintro ε f ⟨θ, hθ, rfl⟩
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * Φ θ (x i)|
          ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * Φ θ (x i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, √(Fintype.card κ : ℝ) * (D / 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr hN_pos.le)
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hpt_bdd θ hθ i]
        _ = √(Fintype.card κ : ℝ) * (D / 2) := by simp [hN_pos.ne']
    have hrad_tendsto : ∀ ε : κ → ℤˣ,
        Tendsto (fun m ↦ rad_sSup ε (S m : Set (α → ℝ))) atTop (𝓝 (rad_sSup ε (Φ '' Θ₀))) := by
      intro ε
      have hS_mono : Monotone fun m ↦ rad_sSup ε (S m : Set (α → ℝ)) := fun a b hab ↦
        csSup_le_csSup ⟨√(Fintype.card κ : ℝ) * (D / 2), by
          rintro _ ⟨f, hf, hEq⟩; subst hEq; exact hrad_bdd ε f (hS_sub b hf)⟩
          (Set.Nonempty.image _ ⟨0, hS0 a⟩)
          (Set.image_mono (Finset.coe_subset.mpr (Finset.image_subset_image
            (Finset.range_mono (Nat.add_le_add_right hab 1)))))
      have hB : BddAbove (Set.range fun m ↦ rad_sSup ε (S m : Set (α → ℝ))) :=
        ⟨√(Fintype.card κ : ℝ) * (D / 2), by
          rintro _ ⟨m, rfl⟩
          exact csSup_le (Set.Nonempty.image _ ⟨0, hS0 m⟩) (by
            rintro _ ⟨f, hf, hEq⟩; subst hEq; exact hrad_bdd ε f (hS_sub m hf))⟩
      have hsup_eq : (⨆ m, rad_sSup ε (S m : Set (α → ℝ))) = rad_sSup ε (Φ '' Θ₀) := by
        have hB0 : BddAbove ((fun f ↦
            |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' (Φ '' Θ₀)) :=
          ⟨√(Fintype.card κ : ℝ) * (D / 2), by
            rintro _ ⟨f, hf, hEq⟩; subst hEq; exact hrad_bdd ε f (Set.image_mono hΘ₀_sub hf)⟩
        refine le_antisymm (ciSup_le fun m ↦ csSup_le_csSup hB0 (Set.Nonempty.image _ ⟨0, hS0 m⟩)
          (Set.image_mono (hS_sub0 m))) (csSup_le (Set.Nonempty.image _ ⟨0, θ₀, Set.mem_insert θ₀ _,
            hΦ₀⟩) ?_)
        rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
        have hmem_m : ∃ m : ℕ, Φ θ ∈ (S m : Set (α → ℝ)) := by
          rw [hg_eq] at hθ; obtain ⟨r, rfl⟩ := hθ
          exact ⟨r + 1, Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨r + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)⟩
        obtain ⟨m, hm⟩ := hmem_m
        have hBm : BddAbove ((fun f ↦
            |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) ''
              (S m : Set (α → ℝ))) :=
          ⟨√(Fintype.card κ : ℝ) * (D / 2), by
            rintro _ ⟨f, hf, hEq⟩; subst hEq; exact hrad_bdd ε f (hS_sub m hf)⟩
        exact (le_csSup hBm (Set.mem_image_of_mem _ hm)).trans (le_ciSup hB m)
      rw [← hsup_eq]
      exact tendsto_atTop_ciSup hS_mono hB
    have htend_avg : Tendsto (fun m ↦ absEmpiricalRademacherComplexity (S m : Set (α → ℝ)) x)
        atTop (𝓝 (absEmpiricalRademacherComplexity (Φ '' Θ₀) x)) := by
      simp_rw [absEmpiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
      exact (tendsto_finsetSum Finset.univ fun ε _ ↦ hrad_tendsto ε).div_const _
    exact le_of_tendsto htend_avg (Eventually.of_forall hS_bound)

end VolumetricCoveringAndDudley

/-! ### 2. Koltchinskii's Local Expected Rademacher Complexity Bound -/

section KoltchinskiiLocalization

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hf2_int : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) μ := hf2_int.sub (hf_int.const_mul (2 * m))
  have hnonneg : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * f ω) + m ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add h1 (integrable_const (m ^ 2)),
    integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnonneg
  dsimp only [m] at hnonneg ⊢; linarith

private lemma quad_fixed_point_bound {R σ B α : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hα : 0 ≤ α) (hq : R ^ 2 ≤ α ^ 2 * (2 * σ ^ 2 + 4 * B * R)) :
    R ≤ √2 * α * σ + 4 * B * α ^ 2 := by
  have hsq : (R - 2 * B * α ^ 2) ^ 2 ≤ (√2 * α * σ + 2 * B * α ^ 2) ^ 2 := by
    have h1 : (R - 2 * B * α ^ 2) ^ 2 = R ^ 2 - 4 * B * α ^ 2 * R + 4 * B ^ 2 * α ^ 4 := by ring
    have h2 : (√2 * α * σ + 2 * B * α ^ 2) ^ 2 =
        2 * α ^ 2 * σ ^ 2 + 4 * √2 * B * α ^ 3 * σ + 4 * B ^ 2 * α ^ 4 := by
      calc (√2 * α * σ + 2 * B * α ^ 2) ^ 2
          = (√2) ^ 2 * α ^ 2 * σ ^ 2 + 4 * √2 * B * α ^ 3 * σ + 4 * B ^ 2 * α ^ 4 := by ring
        _ = 2 * α ^ 2 * σ ^ 2 + 4 * √2 * B * α ^ 3 * σ + 4 * B ^ 2 * α ^ 4 := by
            rw [Real.sq_sqrt zero_le_two]
    have hcross : 0 ≤ 4 * √2 * B * α ^ 3 * σ := by positivity
    linarith
  linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]

private lemma abs_sq_clip_sub_le {B : ℝ} (hB : 0 ≤ B) (u v : ℝ) :
    |(max (-B) (min B u)) ^ 2 - (max (-B) (min B v)) ^ 2| ≤ 2 * B * |u - v| := by
  let cu : ℝ := max (-B) (min B u)
  let cv : ℝ := max (-B) (min B v)
  have hcu : |cu| ≤ B := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcv : |cv| ≤ B := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hmin_step : ∀ a b : ℝ, min B a ≤ min B b + |a - b| := fun a b ↦ by
    rcases le_total B b with hBb | hbB
    · rw [min_eq_left hBb]; exact le_add_of_le_of_nonneg (min_le_left B a) (abs_nonneg (a - b))
    · rw [min_eq_right hbB]
      exact (min_le_right B a).trans (by linarith [le_abs_self (a - b)])
  have hclip_lip : |cu - cv| ≤ |u - v| := by
    dsimp only [cu, cv]; refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : min B v ≤ min B u + |u - v| := by simpa [abs_sub_comm] using hmin_step v u
      have h2 : max (-B) (min B v) ≤ max (-B) (min B u) + |u - v| :=
        max_le (le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _))
          (h1.trans (add_le_add (le_max_right (-B) (min B u)) le_rfl))
      linarith
    · have h2 : max (-B) (min B u) ≤ max (-B) (min B v) + |u - v| :=
        max_le (le_add_of_le_of_nonneg (le_max_left _ _) (abs_nonneg _))
          ((hmin_step u v).trans (add_le_add (le_max_right (-B) (min B v)) le_rfl))
      linarith
  have hsum : |cu + cv| ≤ 2 * B := (abs_add_le cu cv).trans (by linarith)
  calc |cu ^ 2 - cv ^ 2| = |(cu + cv) * (cu - cv)| := by ring_nf
    _ = |cu + cv| * |cu - cv| := abs_mul _ _
    _ ≤ (2 * B) * |u - v| := mul_le_mul hsum hclip_lip (abs_nonneg _) (by positivity)

/-- **Koltchinskii's local expected Rademacher complexity bound** (additive form) for a
bounded Lipschitz parametric class over a finite-dimensional closed ball under heterogeneous
independent coordinate laws `P : κ → Measure α`. -/
theorem integral_absEmpiricalRademacherComplexity_image_le_add {α κ E : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {Θ : Set E} {θ₀ : E} {R L B σ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hB : 0 < B)
    (hσ_pos : 0 < σ) (hσB : σ ≤ B)
    (hΘ : Θ ⊆ Metric.closedBall θ₀ R) (hθ₀ : θ₀ ∈ Θ) {Φ : E → α → ℝ} (hΦ₀ : Φ θ₀ = 0)
    (hmeas : ∀ θ ∈ Θ, Measurable (Φ θ))
    (hbdd : ∀ θ ∈ Θ, ∀ a : α, |Φ θ a| ≤ B)
    (hlip : ∀ (x : κ → α) (θ₁ θ₂ : E), θ₁ ∈ Θ → θ₂ ∈ Θ →
      empiricalL2Dist x (Φ θ₁) (Φ θ₂) ≤ L * ‖θ₁ - θ₂‖)
    (hvar : ∀ θ ∈ Θ, marginalMeanExpectation P (fun a ↦ (Φ θ a) ^ 2) ≤ σ ^ 2) :
    let d : ℕ := max (Module.finrank ℝ E) 1
    let N : ℝ := (Fintype.card κ : ℝ)
    let Γ : ℝ := 1 + Real.log ((4 * L * R + 2 * B) / σ)
    ∫ x : κ → α, absEmpiricalRademacherComplexity (Φ '' Θ) x ∂Measure.pi P ≤
      72 * √2 * σ * √((d : ℝ) * Γ / N) + 20736 * B * (d : ℝ) * Γ / N := by
  intro d N Γ
  let μ : Measure (κ → α) := Measure.pi P
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hΓ_ge : 1 ≤ Γ := by
    have hge2 : 2 ≤ (4 * L * R + 2 * B) / σ := (le_div_iff₀ hσ_pos).mpr (by nlinarith)
    dsimp only [Γ]; linarith [Real.log_nonneg (by linarith : 1 ≤ (4 * L * R + 2 * B) / σ)]
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense Θ
  let Θ₀ : Set E := insert θ₀ (Subtype.val '' D₀)
  have hΘ₀_sub : Θ₀ ⊆ Θ := Set.insert_subset hθ₀ (Set.image_subset_iff.mpr fun w _ ↦ w.2)
  have hΘ₀_cnt : Θ₀.Countable := (hD₀_cnt.image _).insert θ₀
  have hΘ₀_ne : Θ₀.Nonempty := ⟨θ₀, Set.mem_insert θ₀ _⟩
  let ℱ₀ : Set (α → ℝ) := Φ '' Θ₀
  have hℱ₀_cnt : ℱ₀.Countable := hΘ₀_cnt.image Φ
  have hℱ₀_meas : ∀ f ∈ ℱ₀, Measurable f := by rintro _ ⟨θ, hθ, rfl⟩; exact hmeas θ (hΘ₀_sub hθ)
  have hℱ₀_bdd : ∀ f ∈ ℱ₀, ∀ a : α, |f a| ≤ B := by
    rintro _ ⟨θ, hθ, rfl⟩ a; exact hbdd θ (hΘ₀_sub hθ) a
  have hsample_approx : ∀ (x : κ → α), ∀ θ ∈ Θ, ∃ u : ℕ → E, (∀ k, u k ∈ Θ₀) ∧
      ∀ i : κ, Tendsto (fun k ↦ Φ (u k) (x i)) atTop (𝓝 (Φ θ (x i))) := by
    intro x θ hθ
    obtain ⟨v, hv_mem, hv_tend⟩ := mem_closure_iff_seq_limit.mp (hD₀_dense ⟨θ, hθ⟩)
    refine ⟨fun k ↦ (v k).1,
      fun k ↦ Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hv_mem k)), fun i ↦ ?_⟩
    have hcont_i : Continuous (fun w : Θ ↦ Φ w.1 (x i)) := Metric.continuous_iff.mpr fun w ε hε ↦ by
      let C_lip : ℝ := √N * L + 1
      refine ⟨ε / C_lip, div_pos hε (by positivity), fun w' hdist ↦ ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm] at hdist; rw [Real.dist_eq]
      have h1 := abs_eval_sub_le_sqrt_card_mul_empiricalL2Dist x (Φ w'.1) (Φ w.1) i
      have h2 := hlip x w'.1 w.1 w'.2 w.2
      calc |Φ w'.1 (x i) - Φ w.1 (x i)|
          ≤ √N * (L * ‖w'.1 - w.1‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
        _ < C_lip * (ε / C_lip) := by
            have hle : √N * L * ‖w'.1 - w.1‖ ≤ C_lip * ‖w'.1 - w.1‖ :=
              mul_le_mul_of_nonneg_right (by dsimp only [C_lip]; linarith) (norm_nonneg _)
            calc √N * (L * ‖w'.1 - w.1‖) = √N * L * ‖w'.1 - w.1‖ := by ring
              _ ≤ C_lip * ‖w'.1 - w.1‖ := hle
              _ < C_lip * (ε / C_lip) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    exact hcont_i.continuousAt.tendsto.comp hv_tend
  have hrad_eq : ∀ x : κ → α,
      absEmpiricalRademacherComplexity (Φ '' Θ) x = absEmpiricalRademacherComplexity ℱ₀ x :=
    fun x ↦ absEmpiricalRademacherComplexity_image_eq_of_sample_approx hΘ₀_sub
      (Set.mem_insert θ₀ _) hΦ₀ x (hsample_approx x)
  let R_pop : ℝ := ∫ x : κ → α, absEmpiricalRademacherComplexity ℱ₀ x ∂μ
  rw [integral_congr_ae (ae_of_all _ hrad_eq)]
  change R_pop ≤ _
  have hrad_meas : Measurable (absEmpiricalRademacherComplexity ℱ₀ : (κ → α) → ℝ) :=
    measurable_absEmpiricalRademacherComplexity hℱ₀_cnt hℱ₀_meas
  have hrad_int : Integrable (absEmpiricalRademacherComplexity ℱ₀) μ :=
    (integrable_const B).mono' hrad_meas.aestronglyMeasurable (ae_of_all _ fun x ↦
      (Real.norm_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)).trans_le
        (absEmpiricalRademacherComplexity_le_of_bdd hB.le fun f hf i ↦ hℱ₀_bdd f hf (x i)))
  have hR_pop_nn : 0 ≤ R_pop := integral_nonneg fun x ↦ absEmpiricalRademacherComplexity_nonneg _ _
  let D_sup : (κ → α) → ℝ := fun x ↦ sSup ((fun θ ↦ empiricalL2Dist x (Φ θ) 0 ^ 2) '' Θ₀)
  have hD_sup_bdd_pt : ∀ x : κ → α, ∀ θ ∈ Θ, 0 ≤ empiricalL2Dist x (Φ θ) 0 ^ 2 ∧
      empiricalL2Dist x (Φ θ) 0 ^ 2 ≤ B ^ 2 := fun x θ hθ ↦ ⟨sq_nonneg _, by
    rw [empiricalL2Dist_sq, empiricalExpectation_def]
    calc N⁻¹ * ∑ i : κ, (Φ θ (x i) - (0 : α → ℝ) (x i)) ^ 2
        ≤ N⁻¹ * ∑ _i : κ, B ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hN_pos.le)
          simp only [Pi.zero_apply, sub_zero]; rw [← sq_abs (Φ θ (x i))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbdd θ hθ (x i)) 2
      _ = B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show (Fintype.card κ : ℝ) = N from rfl, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]⟩
  have hD_sup_nn : ∀ x, 0 ≤ D_sup x := fun x ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
  have hD_sup_le_B2 : ∀ x, D_sup x ≤ B ^ 2 := fun x ↦
    csSup_le (hΘ₀_ne.image _) fun _ ⟨θ, hθ, h⟩ ↦ h ▸ (hD_sup_bdd_pt x θ (hΘ₀_sub hθ)).2
  have hD_sup_meas : Measurable D_sup := by
    refine Measurable.sSup hΘ₀_cnt fun θ hθ ↦ ?_
    simp_rw [empiricalL2Dist_sq, empiricalExpectation_def, Pi.zero_apply, sub_zero]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hmeas θ (hΘ₀_sub hθ)).comp (measurable_pi_apply i)).pow_const 2)
  have hD_sup_int : Integrable D_sup μ :=
    (integrable_const (B ^ 2)).mono' hD_sup_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (hD_sup_nn x)).trans_le (hD_sup_le_B2 x))
  let D_trunc : (κ → α) → ℝ := fun x ↦ max (√(D_sup x)) σ
  have hD_trunc_ge : ∀ x, σ ≤ D_trunc x := fun x ↦ le_max_right _ _
  have hD_trunc_le : ∀ x, D_trunc x ≤ B := fun x ↦
    max_le ((Real.sqrt_le_sqrt (hD_sup_le_B2 x)).trans_eq (Real.sqrt_sq hB.le)) hσB
  have hD_trunc_meas : Measurable D_trunc := (hD_sup_meas.sqrt).max measurable_const
  have hD_trunc_int : Integrable D_trunc μ :=
    (integrable_const B).mono' hD_trunc_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (hσ_pos.le.trans (hD_trunc_ge x))).trans_le
        (hD_trunc_le x))
  have hD_trunc_sq_int : Integrable (fun x ↦ D_trunc x ^ 2) μ :=
    (integrable_const (B ^ 2)).mono' (hD_trunc_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hσ_pos.le.trans (hD_trunc_ge x)) (hD_trunc_le x) 2)
  have hrad_θ_le : ∀ (x : κ → α), ∀ θ ∈ Θ, empiricalL2Dist x (Φ θ) 0 ≤ D_trunc x := by
    intro x θ hθ
    obtain ⟨u, hu_mem, hu_tend⟩ := hsample_approx x θ hθ
    have hlim_dist : Tendsto (fun k ↦ empiricalL2Dist x (Φ (u k)) 0) atTop
        (𝓝 (empiricalL2Dist x (Φ θ) 0)) := by
      simp_rw [empiricalL2Dist_def, empiricalExpectation_def, Pi.zero_apply, sub_zero]
      exact (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
        (hu_tend i).pow 2)).sqrt
    have hle_sqrt : empiricalL2Dist x (Φ θ) 0 ≤ √(D_sup x) := by
      refine le_of_tendsto hlim_dist (Eventually.of_forall fun k ↦ ?_)
      have hsq_le : empiricalL2Dist x (Φ (u k)) 0 ^ 2 ≤ D_sup x :=
        le_csSup ⟨B ^ 2, fun _ ⟨w, hw, h⟩ ↦ h ▸ (hD_sup_bdd_pt x w (hΘ₀_sub hw)).2⟩
          ⟨u k, hu_mem k, rfl⟩
      calc empiricalL2Dist x (Φ (u k)) 0
          = √(empiricalL2Dist x (Φ (u k)) 0 ^ 2) :=
            (Real.sqrt_sq (empiricalL2Dist_nonneg x _ _)).symm
        _ ≤ √(D_sup x) := Real.sqrt_le_sqrt hsq_le
    exact hle_sqrt.trans (le_max_left _ _)
  let α_rate : ℝ := 72 * √((d : ℝ) * Γ / N)
  have hα_nn : 0 ≤ α_rate := by positivity
  have hpt_rad : ∀ x : κ → α, absEmpiricalRademacherComplexity ℱ₀ x ≤ α_rate * D_trunc x := by
    intro x; rw [← hrad_eq x]
    have h2D : 0 < 2 * D_trunc x := by linarith [hD_trunc_ge x]
    have hch := absEmpiricalRademacherComplexity_image_le_of_closedBall hR hL h2D hΘ hθ₀ hΦ₀ x
      (fun θ₁ hθ₁ θ₂ hθ₂ ↦ hlip x θ₁ θ₂ hθ₁ hθ₂) fun θ hθ ↦ by
        rw [show 2 * D_trunc x / 2 = D_trunc x by ring]; exact hrad_θ_le x θ hθ
    have hratio : (8 * L * R + 2 * (2 * D_trunc x)) / (2 * D_trunc x) ≤
        (4 * L * R + 2 * B) / σ := by
      have hnum : 8 * L * R + 2 * (2 * D_trunc x) ≤ 2 * (4 * L * R + 2 * B) := by
        linarith [hD_trunc_le x]
      have hden : 2 * σ ≤ 2 * D_trunc x := by linarith [hD_trunc_ge x]
      calc (8 * L * R + 2 * (2 * D_trunc x)) / (2 * D_trunc x)
          ≤ (2 * (4 * L * R + 2 * B)) / (2 * D_trunc x) := div_le_div_of_nonneg_right hnum h2D.le
        _ ≤ (2 * (4 * L * R + 2 * B)) / (2 * σ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (4 * L * R + 2 * B) / σ := by field_simp
    have hlog_le : 1 + Real.log ((8 * L * R + 2 * (2 * D_trunc x)) / (2 * D_trunc x)) ≤ Γ := by
      dsimp only [Γ]; refine add_le_add le_rfl (Real.log_le_log (by positivity) hratio)
    have hsqrt_le : √((d : ℝ) *
        (1 + Real.log ((8 * L * R + 2 * (2 * D_trunc x)) / (2 * D_trunc x))) / N) ≤
        √((d : ℝ) * Γ / N) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg d)) hN_pos.le)
    calc absEmpiricalRademacherComplexity (Φ '' Θ) x
        ≤ 36 * (2 * D_trunc x) * √((d : ℝ) *
            (1 + Real.log ((8 * L * R + 2 * (2 * D_trunc x)) / (2 * D_trunc x))) / N) := hch
      _ ≤ 36 * (2 * D_trunc x) * √((d : ℝ) * Γ / N) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = α_rate * D_trunc x := by dsimp only [α_rate]; ring
  have hR_le_ED : R_pop ≤ α_rate * ∫ x : κ → α, D_trunc x ∂μ :=
    (integral_mono hrad_int (hD_trunc_int.const_mul α_rate) hpt_rad).trans_eq
      (integral_const_mul _ _)
  have hD_trunc_sq_le : ∀ x : κ → α, D_trunc x ^ 2 ≤ σ ^ 2 + D_sup x := fun x ↦ by
    dsimp only [D_trunc]
    rcases le_total (√(D_sup x)) σ with hle | hge
    · rw [max_eq_right hle]; linarith [hD_sup_nn x]
    · rw [max_eq_left hge, Real.sq_sqrt (hD_sup_nn x)]; linarith [sq_nonneg σ]
  have hED_sq : ∫ x : κ → α, D_trunc x ^ 2 ∂μ ≤ σ ^ 2 + ∫ x : κ → α, D_sup x ∂μ := by
    calc ∫ x : κ → α, D_trunc x ^ 2 ∂μ
        ≤ ∫ x : κ → α, (σ ^ 2 + D_sup x) ∂μ :=
          integral_mono hD_trunc_sq_int ((integrable_const (σ ^ 2)).add hD_sup_int) hD_trunc_sq_le
      _ = σ ^ 2 + ∫ x : κ → α, D_sup x ∂μ := by
          rw [integral_add (integrable_const _) hD_sup_int, integral_const, probReal_univ, one_smul]
  let sqClip : ℝ → ℝ := fun u ↦ (max (-B) (min B u)) ^ 2
  have hsqClip_eq : ∀ θ ∈ Θ₀, ∀ a : α, sqClip (Φ θ a) = (Φ θ a) ^ 2 := fun θ hθ a ↦ by
    dsimp only [sqClip]; have hbd := abs_le.mp (hbdd θ (hΘ₀_sub hθ) a)
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  let ℱ₂ : Set (α → ℝ) := (fun f a ↦ sqClip (f a)) '' ℱ₀
  have hℱ₂_eq : ℱ₂ = (fun θ a ↦ (Φ θ a) ^ 2) '' Θ₀ := by
    ext g; simp only [ℱ₂, ℱ₀, Set.mem_image]
    refine ⟨?_, fun ⟨θ, hθ, h⟩ ↦ ⟨Φ θ, ⟨θ, hθ, rfl⟩, h ▸ funext fun a ↦ hsqClip_eq θ hθ a⟩⟩
    rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩; exact ⟨θ, hθ, funext fun a ↦ (hsqClip_eq θ hθ a).symm⟩
  have hD_sup_pt_bound : ∀ x : κ → α, D_sup x ≤ σ ^ 2 + nonIIDSupExcess ℱ₂ P x := by
    intro x; dsimp only [D_sup]; refine csSup_le (hΘ₀_ne.image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩; dsimp only; rw [empiricalL2Dist_sq]
    have hmean_le : marginalMeanExpectation P (fun a ↦ (Φ θ a) ^ 2) ≤ σ ^ 2 :=
      hvar θ (hΘ₀_sub hθ)
    have hexc_le : empiricalExpectation x (fun a ↦ (Φ θ a) ^ 2) -
        marginalMeanExpectation P (fun a ↦ (Φ θ a) ^ 2) ≤ nonIIDSupExcess ℱ₂ P x := by
      rw [hℱ₂_eq, nonIIDSupExcess_def]
      refine le_csSup ⟨2 * B ^ 2, ?_⟩ ⟨fun a ↦ (Φ θ a) ^ 2, ⟨θ, hθ, rfl⟩, rfl⟩
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact (le_abs_self _).trans (abs_emp_sub_marginalMean_le_two_mul P (sq_nonneg B)
        ((hmeas w (hΘ₀_sub hw)).pow_const 2) (fun z ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd w (hΘ₀_sub hw) z) 2) x)
    simp only [Pi.zero_apply, sub_zero]
    linarith
  have hℱ₂_cnt : ℱ₂.Countable := hℱ₀_cnt.image _
  have hℱ₂_meas : ∀ g ∈ ℱ₂, Measurable g := by
    rw [hℱ₂_eq]; rintro _ ⟨θ, hθ, rfl⟩; exact (hmeas θ (hΘ₀_sub hθ)).pow_const 2
  have hℱ₂_bdd : ∀ g ∈ ℱ₂, ∀ a : α, |g a| ≤ B ^ 2 := by
    rw [hℱ₂_eq]; rintro _ ⟨θ, hθ, rfl⟩ a
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd θ (hΘ₀_sub hθ) a) 2
  have hE_exc : ∫ x : κ → α, nonIIDSupExcess ℱ₂ P x ∂μ ≤
      2 * ∫ x : κ → α, empiricalRademacherComplexity ℱ₂ x ∂μ :=
    integral_nonIIDSupExcess_le_two_mul_of_bdd P hℱ₂_cnt hℱ₂_meas (sq_nonneg B) hℱ₂_bdd
  have hcontr : ∀ x : κ → α,
      empiricalRademacherComplexity ℱ₂ x ≤ 2 * B * absEmpiricalRademacherComplexity ℱ₀ x := by
    intro x
    have hbdd_x : ∃ C, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ C := ⟨B, fun f hf i ↦ hℱ₀_bdd f hf (x i)⟩
    exact (empiricalRademacherComplexity_comp_lipschitz_le hbdd_x (by positivity : 0 ≤ 2 * B)
      sqClip (abs_sq_clip_sub_le hB.le)).trans (mul_le_mul_of_nonneg_left
        (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hbdd_x) (by positivity))
  have hrad₂_int : Integrable (empiricalRademacherComplexity ℱ₂) μ :=
    (integrable_const (B ^ 2)).mono'
      (measurable_empiricalRademacherComplexity hℱ₂_cnt hℱ₂_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hb2 : ∃ C, ∀ g ∈ ℱ₂, ∀ i : κ, |g (x i)| ≤ C := ⟨B ^ 2, fun g hg i ↦ hℱ₂_bdd g hg (x i)⟩
        rw [Real.norm_of_nonneg (empiricalRademacherComplexity_nonneg hb2)]
        exact (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hb2).trans
          (absEmpiricalRademacherComplexity_le_of_bdd (sq_nonneg B) fun g hg i ↦
            hℱ₂_bdd g hg (x i)))
  have hE_Dsup : ∫ x : κ → α, D_sup x ∂μ ≤ σ ^ 2 + 4 * B * R_pop := by
    have hexc_int : Integrable (nonIIDSupExcess ℱ₂ P) μ :=
      integrable_nonIIDSupExcess_of_osc P hℱ₂_cnt hℱ₂_meas
        (fun g hg i ↦ Integrable.of_bound (hℱ₂_meas g hg).aestronglyMeasurable (B ^ 2)
          (ae_of_all _ fun a ↦ (Real.norm_eq_abs _).trans_le (hℱ₂_bdd g hg a)))
        (by positivity : 0 ≤ 2 * B ^ 2)
        (fun g hg a b ↦ by linarith [abs_sub (g a) (g b), hℱ₂_bdd g hg a, hℱ₂_bdd g hg b])
    have h1 : ∫ x : κ → α, D_sup x ∂μ ≤ σ ^ 2 + ∫ x : κ → α, nonIIDSupExcess ℱ₂ P x ∂μ := by
      calc ∫ x : κ → α, D_sup x ∂μ
          ≤ ∫ x : κ → α, (σ ^ 2 + nonIIDSupExcess ℱ₂ P x) ∂μ :=
            integral_mono hD_sup_int ((integrable_const _).add hexc_int) hD_sup_pt_bound
        _ = σ ^ 2 + ∫ x : κ → α, nonIIDSupExcess ℱ₂ P x ∂μ := by
            rw [integral_add (integrable_const _) hexc_int, integral_const, probReal_univ, one_smul]
    have h2 : ∫ x : κ → α, empiricalRademacherComplexity ℱ₂ x ∂μ ≤ 2 * B * R_pop :=
      (integral_mono hrad₂_int (hrad_int.const_mul _) hcontr).trans_eq (integral_const_mul _ _)
    linarith
  have hquad : R_pop ^ 2 ≤ α_rate ^ 2 * (2 * σ ^ 2 + 4 * B * R_pop) := by
    have hjensen := sq_integral_le_integral_sq hD_trunc_int hD_trunc_sq_int
    calc R_pop ^ 2 ≤ (α_rate * ∫ x : κ → α, D_trunc x ∂μ) ^ 2 :=
          pow_le_pow_left₀ hR_pop_nn hR_le_ED 2
      _ = α_rate ^ 2 * (∫ x : κ → α, D_trunc x ∂μ) ^ 2 := by ring
      _ ≤ α_rate ^ 2 * ∫ x : κ → α, D_trunc x ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left hjensen (sq_nonneg α_rate)
      _ ≤ α_rate ^ 2 * (2 * σ ^ 2 + 4 * B * R_pop) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg α_rate)
  have hfp := quad_fixed_point_bound hσ_pos.le hB.le hα_nn hquad
  have hα_sq : α_rate ^ 2 = 5184 * ((d : ℝ) * Γ / N) := by
    dsimp only [α_rate]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  calc R_pop ≤ √2 * α_rate * σ + 4 * B * α_rate ^ 2 := hfp
    _ = 72 * √2 * σ * √((d : ℝ) * Γ / N) + 20736 * B * (d : ℝ) * Γ / N := by
        rw [hα_sq]; dsimp only [α_rate]; ring

/-- **Koltchinskii's local expected Rademacher complexity bound** (maximum form) for a
bounded Lipschitz parametric class over a finite-dimensional closed ball under heterogeneous
independent coordinate laws `P : κ → Measure α`. -/
theorem integral_absEmpiricalRademacherComplexity_image_le_max {α κ E : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : κ → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {Θ : Set E} {θ₀ : E} {R L B σ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hB : 0 < B)
    (hσ_pos : 0 < σ) (hσB : σ ≤ B)
    (hΘ : Θ ⊆ Metric.closedBall θ₀ R) (hθ₀ : θ₀ ∈ Θ) {Φ : E → α → ℝ} (hΦ₀ : Φ θ₀ = 0)
    (hmeas : ∀ θ ∈ Θ, Measurable (Φ θ))
    (hbdd : ∀ θ ∈ Θ, ∀ a : α, |Φ θ a| ≤ B)
    (hlip : ∀ (x : κ → α) (θ₁ θ₂ : E), θ₁ ∈ Θ → θ₂ ∈ Θ →
      empiricalL2Dist x (Φ θ₁) (Φ θ₂) ≤ L * ‖θ₁ - θ₂‖)
    (hvar : ∀ θ ∈ Θ, marginalMeanExpectation P (fun a ↦ (Φ θ a) ^ 2) ≤ σ ^ 2) :
    let d : ℕ := max (Module.finrank ℝ E) 1
    let N : ℝ := (Fintype.card κ : ℝ)
    let Γ : ℝ := 1 + Real.log ((4 * L * R + 2 * B) / σ)
    ∫ x : κ → α, absEmpiricalRademacherComplexity (Φ '' Θ) x ∂Measure.pi P ≤
      20840 * max (σ * √((d : ℝ) * Γ / N)) (B * (d : ℝ) * Γ / N) := by
  intro d N Γ
  have hΓ_ge : 1 ≤ Γ := by
    have hge2 : 2 ≤ (4 * L * R + 2 * B) / σ := (le_div_iff₀ hσ_pos).mpr (by nlinarith)
    dsimp only [Γ]; linarith [Real.log_nonneg (by linarith : 1 ≤ (4 * L * R + 2 * B) / σ)]
  have hadd := integral_absEmpiricalRademacherComplexity_image_le_add P hR hL hB hσ_pos hσB
    hΘ hθ₀ hΦ₀ hmeas hbdd hlip hvar
  let T₁ : ℝ := σ * √((d : ℝ) * Γ / N)
  let T₂ : ℝ := B * (d : ℝ) * Γ / N
  have hT₁_nn : 0 ≤ T₁ := mul_nonneg hσ_pos.le (Real.sqrt_nonneg _)
  have hT₂_nn : 0 ≤ T₂ := by dsimp only [T₂]; positivity
  have h72 : 72 * √2 ≤ 104 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hadd' : ∫ x : κ → α, absEmpiricalRademacherComplexity (Φ '' Θ) x ∂Measure.pi P ≤
      72 * √2 * T₁ + 20736 * T₂ := by
    refine hadd.trans_eq ?_; dsimp only [T₁, T₂]; ring
  calc ∫ x : κ → α, absEmpiricalRademacherComplexity (Φ '' Θ) x ∂Measure.pi P
      ≤ 72 * √2 * T₁ + 20736 * T₂ := hadd'
    _ ≤ 104 * max T₁ T₂ + 20736 * max T₁ T₂ :=
        add_le_add (mul_le_mul h72 (le_max_left T₁ T₂) hT₁_nn (by norm_num))
          (mul_le_mul_of_nonneg_left (le_max_right T₁ T₂) (by norm_num))
    _ = 20840 * max T₁ T₂ := by ring

end KoltchinskiiLocalization

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: on `E = ℝ` (`finrank ℝ ℝ = 1`), `Θ = closedBall 0 1`, and two i.i.d.
symmetric Rademacher coordinates, the clipped linear family
`Φ θ a = (1 / 2) * θ * max (-1) (min 1 a)` satisfies every hypothesis of Koltchinskii's local
Rademacher bound with `R = 1`, `L = 1`, `B = 1`, `σ = 1 / 2`, and has strictly positive expected
Rademacher complexity `1 / 4`. -/
theorem exists_nontrivial_localRademacher_closedBall_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      ∃ (Θ : Set ℝ) (Φ : ℝ → ℝ → ℝ),
        Θ ⊆ Metric.closedBall (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Θ ∧ Φ 0 = 0 ∧
        (∀ θ ∈ Θ, Measurable (Φ θ)) ∧
        (∀ θ ∈ Θ, ∀ a : ℝ, |Φ θ a| ≤ 1) ∧
        (∀ (x : Fin 2 → ℝ) (θ₁ θ₂ : ℝ), θ₁ ∈ Θ → θ₂ ∈ Θ →
          empiricalL2Dist x (Φ θ₁) (Φ θ₂) ≤ 1 * ‖θ₁ - θ₂‖) ∧
        (∀ θ ∈ Θ,
          marginalMeanExpectation (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)
            (fun a ↦ (Φ θ a) ^ 2) ≤ (1 / 2 : ℝ) ^ 2) ∧
        0 < ∫ x : Fin 2 → ℝ, absEmpiricalRademacherComplexity (Φ '' Θ) x
          ∂Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) := by
  let _ := Classical.decEq (Fin 2)
  let clip : ℝ → ℝ := fun a ↦ max (-1) (min 1 a)
  let Θ : Set ℝ := Metric.closedBall (0 : ℝ) 1
  let Φ : ℝ → ℝ → ℝ := fun θ a ↦ (1 / 2 : ℝ) * θ * clip a
  let P : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  have hclip_meas : Measurable clip := measurable_const.max (measurable_const.min measurable_id)
  have hclip_abs : ∀ a, |clip a| ≤ 1 := fun a ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨inferInstance, inferInstance, Θ, Φ, Subset.rfl,
    Metric.mem_closedBall_self zero_le_one, by ext a; simp [Φ],
    fun θ _ ↦ measurable_const.mul hclip_meas, ?_, ?_, ?_, ?_⟩
  · intro θ hθ a
    have hθ_abs : |θ| ≤ 1 := by simpa [Θ, Real.dist_eq] using Metric.mem_closedBall.mp hθ
    dsimp only [Φ]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_nonneg θ, hclip_abs a]
  · intro x θ₁ θ₂ _ _
    rw [one_mul, empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
    have hsum : ∑ i : Fin 2, (Φ θ₁ (x i) - Φ θ₂ (x i)) ^ 2 ≤ 2 * ‖θ₁ - θ₂‖ ^ 2 := by
      have hterm : ∀ i : Fin 2, (Φ θ₁ (x i) - Φ θ₂ (x i)) ^ 2 ≤ ‖θ₁ - θ₂‖ ^ 2 := fun i ↦ by
        have heq : Φ θ₁ (x i) - Φ θ₂ (x i) = (1 / 2 : ℝ) * (θ₁ - θ₂) * clip (x i) := by
          dsimp only [Φ]; ring
        rw [heq, ← sq_abs, Real.norm_eq_abs]
        have habs : |(1 / 2 : ℝ) * (θ₁ - θ₂) * clip (x i)| ≤ |θ₁ - θ₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          nlinarith [abs_nonneg (θ₁ - θ₂), hclip_abs (x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ i : Fin 2, (Φ θ₁ (x i) - Φ θ₂ (x i)) ^ 2
          ≤ ∑ _i : Fin 2, ‖θ₁ - θ₂‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * ‖θ₁ - θ₂‖ ^ 2 := by simp
    calc √(((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, (Φ θ₁ (x i) - Φ θ₂ (x i)) ^ 2)
        ≤ √(((2 : ℕ) : ℝ)⁻¹ * (2 * ‖θ₁ - θ₂‖ ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum (by norm_num))
      _ = √(‖θ₁ - θ₂‖ ^ 2) := by congr 1; norm_num; ring
      _ = ‖θ₁ - θ₂‖ := Real.sqrt_sq (norm_nonneg _)
  · intro θ hθ
    have hθ_abs : |θ| ≤ 1 := by simpa [Θ, Real.dist_eq] using Metric.mem_closedBall.mp hθ
    rw [marginalMeanExpectation_const_fun]
    have hsq_eq : (fun a ↦ (Φ θ a) ^ 2) = fun a ↦ ((1 / 4 : ℝ) * θ ^ 2) * clip a ^ 2 := by
      ext a; dsimp only [Φ]; ring
    rw [hsq_eq, integral_const_mul, TauCeti.Probability.integral_rademacherMeasure]
    have hθ_sq : θ ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hθ_abs 2).trans_eq (one_pow 2)
    norm_num [clip]; nlinarith
  · have hlower : ∀ x : Fin 2 → ℝ,
        (1 / 16 : ℝ) * |clip (x 0) + clip (x 1)| ≤
          absEmpiricalRademacherComplexity (Φ '' Θ) x := by
      intro x
      have h1_mem : Φ 1 ∈ Φ '' Θ := ⟨1, by simp [Θ], rfl⟩
      rw [absEmpiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
      have hcard : (Fintype.card (Fin 2 → ℤˣ) : ℝ) = 4 := by
        rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card ℤˣ = 2 from rfl]; norm_num
      rw [hcard]
      have hterm_ge : ∀ ε : Fin 2 → ℤˣ,
          |((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, ((ε i : ℤ) : ℝ) * Φ 1 (x i)| ≤
            sSup ((fun f ↦ |((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ *
              ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' (Φ '' Θ)) := fun ε ↦ by
        refine le_csSup ⟨1, ?_⟩ ⟨Φ 1, h1_mem, rfl⟩
        rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
        have hθ_abs : |θ| ≤ 1 := by simpa [Θ, Real.dist_eq] using Metric.mem_closedBall.mp hθ
        dsimp only
        rw [Fintype.card_fin, Fin.sum_univ_two, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ)⁻¹)]
        have h0 : |((ε 0 : ℤ) : ℝ) * Φ θ (x 0)| ≤ 1 := by
          rcases Int.units_eq_one_or (ε 0) with h | h <;>
            simp [h, Φ, abs_mul] <;> nlinarith [abs_nonneg θ, hclip_abs (x 0)]
        have h1 : |((ε 1 : ℤ) : ℝ) * Φ θ (x 1)| ≤ 1 := by
          rcases Int.units_eq_one_or (ε 1) with h | h <;>
            simp [h, Φ, abs_mul] <;> nlinarith [abs_nonneg θ, hclip_abs (x 1)]
        linarith [abs_add_le (((ε 0 : ℤ) : ℝ) * Φ θ (x 0)) (((ε 1 : ℤ) : ℝ) * Φ θ (x 1))]
      let ε₁ : Fin 2 → ℤˣ := fun _ ↦ 1
      have hε₁_val : |((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, ((ε₁ i : ℤ) : ℝ) * Φ 1 (x i)| =
          (1 / 4 : ℝ) * |clip (x 0) + clip (x 1)| := by
        rw [Fin.sum_univ_two]
        simp only [ε₁, Units.val_one, Int.cast_one, one_mul, Φ, mul_one, ← mul_add, abs_mul]
        norm_num; ring
      have h1_le := Finset.single_le_sum (f := fun ε : Fin 2 → ℤˣ ↦
        sSup ((fun f ↦ |((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' (Φ '' Θ)))
        (fun ε _ ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _) (Finset.mem_univ ε₁)
      have hge := hterm_ge ε₁
      rw [hε₁_val] at hge
      linarith
    have hmeas_rad : Measurable (absEmpiricalRademacherComplexity (Φ '' Θ) : (Fin 2 → ℝ) → ℝ) := by
      refine measurable_absEmpiricalRademacherComplexity_of_pointwiseDense (C := 1) ?_ ?_ ?_
      · exact hasCountablePointwiseDense_image_of_continuous Θ Φ fun a ↦
          (continuous_const.mul continuous_id).mul continuous_const
      · rintro _ ⟨θ, _, rfl⟩; exact measurable_const.mul hclip_meas
      · rintro _ ⟨θ, hθ, rfl⟩ a
        have hθ_abs : |θ| ≤ 1 := by simpa [Θ, Real.dist_eq] using Metric.mem_closedBall.mp hθ
        dsimp only [Φ]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        nlinarith [abs_nonneg θ, hclip_abs a]
    have hrad_int : Integrable (absEmpiricalRademacherComplexity (Φ '' Θ)) (Measure.pi P) :=
      (integrable_const 1).mono' hmeas_rad.aestronglyMeasurable (ae_of_all _ fun x ↦
        (Real.norm_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)).trans_le
          (absEmpiricalRademacherComplexity_le_of_bdd zero_le_one (by
            rintro _ ⟨θ, hθ, rfl⟩ i
            have hθ_abs : |θ| ≤ 1 := by simpa [Θ, Real.dist_eq] using Metric.mem_closedBall.mp hθ
            dsimp only [Φ]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            nlinarith [abs_nonneg θ, hclip_abs (x i)])))
    have hmeas_abs : Measurable fun x : Fin 2 → ℝ ↦ (1 / 16 : ℝ) * |clip (x 0) + clip (x 1)| :=
      measurable_const.mul (continuous_abs.measurable.comp
        ((hclip_meas.comp (measurable_pi_apply 0)).add (hclip_meas.comp (measurable_pi_apply 1))))
    have habs_int : Integrable (fun x : Fin 2 → ℝ ↦ (1 / 16 : ℝ) * |clip (x 0) + clip (x 1)|)
        (Measure.pi P) :=
      (integrable_const (1 / 8 : ℝ)).mono' hmeas_abs.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have := abs_add_le (clip (x 0)) (clip (x 1))
        have := hclip_abs (x 0); have := hclip_abs (x 1); linarith)
    have hmp := measurePreserving_piFinTwo P
    have hmeas_prod : Measurable fun p : ℝ × ℝ ↦ (1 / 16 : ℝ) * |clip p.1 + clip p.2| :=
      measurable_const.mul (continuous_abs.measurable.comp
        ((hclip_meas.comp measurable_fst).add (hclip_meas.comp measurable_snd)))
    have hcomp : ∫ x : Fin 2 → ℝ, (1 / 16 : ℝ) * |clip (x 0) + clip (x 1)| ∂Measure.pi P =
        ∫ p : ℝ × ℝ, (1 / 16 : ℝ) * |clip p.1 + clip p.2| ∂((P 0).prod (P 1)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_prod.aestronglyMeasurable]
      rfl
    have hpos_int :
        0 < ∫ x : Fin 2 → ℝ, (1 / 16 : ℝ) * |clip (x 0) + clip (x 1)| ∂Measure.pi P := by
      rw [hcomp, integral_prod _ (Integrable.of_bound hmeas_prod.aestronglyMeasurable (1 / 8)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_abs]
          have := abs_add_le (clip p.1) (clip p.2)
          have := hclip_abs p.1; have := hclip_abs p.2; linarith))]
      simp only [P, TauCeti.Probability.integral_rademacherMeasure]; norm_num [clip]
    exact hpos_int.trans_le (integral_mono habs_int hrad_int hlower)

/-- Sharpness counterexample for zero centering: for the constant family `Φ θ a = 1` on
`Θ = closedBall 0 1` (`L = 0`, `R = 1`), `absEmpiricalRademacherComplexity (Φ '' Θ) x = 1` on
every `1`-point sample `x : Fin 1 → ℝ`, demonstrating that `Φ θ₀ = 0` cannot be dropped from the
local Rademacher complexity bound. -/
theorem exists_localRademacher_zero_centering_counterexample :
    ∃ (Θ : Set ℝ) (Φ : ℝ → ℝ → ℝ) (x : Fin 1 → ℝ),
      Θ ⊆ Metric.closedBall (0 : ℝ) 1 ∧ (0 : ℝ) ∈ Θ ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, empiricalL2Dist x (Φ θ₁) (Φ θ₂) ≤ 0 * ‖θ₁ - θ₂‖) ∧
      Φ 0 ≠ 0 ∧ absEmpiricalRademacherComplexity (Φ '' Θ) x = 1 := by
  let _ := Classical.decEq (Fin 1)
  refine ⟨Metric.closedBall (0 : ℝ) 1, fun _ _ ↦ 1, fun _ ↦ 0, Subset.rfl,
    Metric.mem_closedBall_self zero_le_one, fun _ _ _ _ ↦ by simp,
    fun h ↦ by simpa using congrFun h 0, ?_⟩
  have himg : (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℝ)) '' Metric.closedBall (0 : ℝ) 1 = {(1 : ℝ → ℝ)} := by
    ext f; simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, by norm_num, h.symm⟩⟩
  rw [himg, absEmpiricalRademacherComplexity_def, Fintype.expect_eq_sum_div_card]
  have hterm : ∀ ε : Fin 1 → ℤˣ, |((ε 0 : ℤ) : ℝ)| = 1 := fun ε ↦ by
    rcases Int.units_eq_one_or (ε 0) with h | h <;> simp [h]
  simp_rw [Set.image_singleton, csSup_singleton, Fintype.card_fin, Fin.sum_univ_one]
  norm_num [hterm, Fintype.card_fun, show Fintype.card ℤˣ = 2 from rfl]

end Witnesses

end ProbabilityTheory
