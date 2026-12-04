module

public import PaperLib.Probability.ParabolicSPDE.TrotterFreeze
public import PaperLib.Probability.ParabolicSPDE.TrotterKernel

/-!
# Trotter Duality Comparison and Two-Solution Laplace Bound

This module combines the backward heat-flow exponential Itô identity (`HeatFlowIto`), the
single-step time-freezing slice bound (`TrotterFreeze`), the one-step dual Taylor expansions
(`TrotterExpansion`), and the uniform dual derivative bounds (`TrotterBounds`) to prove:
* `IsSuperprocessMartingaleSolution.eventually_abs_sub_trotterDual_le`: for any solution `X`,
  finite-rank smooth modes `h`, bounded `C²` nonnegative test function `u`, `a < b`, and bounded
  `ℱ_a`-measurable weight `Z`, the `(n + 1)`-step Trotter dual approximates
  `E[Z exp(-⟨u, X_b⟩)]` up to `(1/2) C_Z A₂ covApproxErr g h X P a b + ε` for large `n`.
* `abs_integral_mul_exp_neg_sub_le_covApproxErr`: for any two solutions `X₁`, `X₂` matching
  exponential Laplace functionals weighted by `Z₁`, `Z₂` at time `a`, their difference at time
  `b > a` is bounded by `(1/2) C_Z A₂ (covApproxErr g h X₁ P₁ a b + covApproxErr g h X₂ P₂ a b)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian Gradient TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section TrotterDualityComparison

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
variable {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
variable {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

private lemma isBoundedC2_heatSemigroupApply_of_c2
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsBoundedC2 w) (t : ℝ≥0) :
    IsBoundedC2 (heatSemigroupApply t w) := by
  by_cases ht : 0 < t
  · exact isBoundedC2_heatSemigroupApply ht hw.measurable hw.2.1
  · have ht0 : t = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ht)
    subst ht0
    have h0 : heatSemigroupApply 0 w = w := by ext x; exact heatSemigroupApply_zero w x
    rwa [h0]

private lemma integrable_doubleIntegral_of_continuous_bdd
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) {B : ℝ} (hB : ∀ p, |F p| ≤ B)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    (∀ x, Integrable (fun y ↦ F (x, y)) ν) ∧
    Integrable (fun x ↦ ∫ y, F (x, y) ∂ν) ν := by
  have hin : ∀ x, Integrable (fun y ↦ F (x, y)) ν := fun x ↦
    (integrable_const B).mono'
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB (x, y))
  refine ⟨hin, ?_⟩
  have hc : Continuous (fun x ↦ ∫ y, F (x, y) ∂ν) :=
    continuous_of_dominated (bound := fun _ ↦ B)
      (fun x ↦ (hin x).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB (x, y))
      (integrable_const B)
      (ae_of_all _ fun y ↦ hF.comp (continuous_id.prodMk continuous_const))
  exact (integrable_const (B * ν.real Set.univ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      refine (norm_integral_le_of_norm_le (integrable_const B)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB (x, y))).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm])

private lemma integrable_modeQuadForm_suite
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (t : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) (hf_nn : ∀ x, 0 ≤ f x) :
    Integrable (fun ω ↦ modeQuadForm h f (X t ω)) P ∧
    Integrable (fun ω ↦ Real.exp (-measurePairing f (X t ω)) * modeQuadForm h f (X t ω)) P := by
  have : IsProbabilityMeasure P := hX.1
  obtain ⟨M, hM⟩ := hf.2.1
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hQ_am : AEStronglyMeasurable (fun ω ↦ modeQuadForm h f (X t ω)) P := by
    simp only [modeQuadForm_def]
    refine (hX.stronglyMeasurable_measurePairing (hf.measurable.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
      t).aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_)
    obtain ⟨B, hB⟩ := (hh_c2 i).2.1
    have hB_nn : 0 ≤ B := (abs_nonneg (h i 0)).trans (hB 0)
    exact (hX.stronglyMeasurable_measurePairing ((hh_c2 i).measurable.mul hf.measurable)
      ⟨B * M, fun x ↦ by
        rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hB x) (hM x) (abs_nonneg _) hB_nn⟩
      t).aestronglyMeasurable.pow 2
  have hY_L2 : MemLp (fun ω ↦ (X t ω).real Set.univ) 2 P := by
    simpa [measurePairing_const_one] using
      (hX.2.2.2.2.1 (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 t
  have hdom : Integrable (fun ω ↦ M ^ 2 *
      ((X t ω).real Set.univ + C_g * ((X t ω).real Set.univ) ^ 2)) P :=
    ((hY_L2.integrable one_le_two).add (hY_L2.integrable_sq.const_mul C_g)).const_mul _
  have hmq_le : ∀ ω, modeQuadForm h f (X t ω) ≤
      M ^ 2 * ((X t ω).real Set.univ + C_g * ((X t ω).real Set.univ) ^ 2) := fun ω ↦ by
    have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
    have hY_nn : 0 ≤ (X t ω).real Set.univ := ENNReal.toReal_nonneg
    have h1 : measurePairing (fun x ↦ (f x) ^ 2) (X t ω) ≤ M ^ 2 * (X t ω).real Set.univ :=
      (le_abs_self _).trans (measurePairing_abs_le fun x ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
    exact (modeQuadForm_le (fun i ↦ (hh_c2 i).continuous) hsum_sq hf.measurable ⟨M, hM⟩ _).trans
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
  have h1 : Integrable (fun ω ↦ modeQuadForm h f (X t ω)) P :=
    hdom.mono' hQ_am (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (modeQuadForm_nonneg h f _)]; exact hmq_le ω)
  have h2 : Integrable
      (fun ω ↦ Real.exp (-measurePairing f (X t ω)) * modeQuadForm h f (X t ω)) P :=
    hdom.mono' ((Real.continuous_exp.comp_aestronglyMeasurable
      (hX.stronglyMeasurable_measurePairing hf.measurable ⟨M, hM⟩ t
        ).aestronglyMeasurable.neg).mul hQ_am) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (modeQuadForm_nonneg h f _)]
      have hexp : Real.exp (-measurePairing f (X t ω)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg hf_nn))
      exact (mul_le_mul hexp (hmq_le ω) (modeQuadForm_nonneg h f _) zero_le_one).trans
        (by linarith))
  exact ⟨h1, h2⟩

private lemma finAvg_modeQuadForm_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ} {C_g : ℝ}
    (hh_cont : ∀ i, Continuous (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {α : Type*} [Fintype α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    {A₂ : ℝ} (hA₂ : ∀ x, finAvg (fun a ↦ (w a x) ^ 2) ≤ A₂)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    finAvg (fun a ↦ modeQuadForm h (w a) ν) ≤
      A₂ * (ν.real Set.univ + C_g * (ν.real Set.univ) ^ 2) := by
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hY_nn : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  have h1 : ∀ a, modeQuadForm h (w a) ν ≤
      (1 + C_g * ν.real Set.univ) * measurePairing (fun x ↦ (w a x) ^ 2) ν := fun a ↦
    modeQuadForm_le hh_cont hsum_sq (hw a).measurable (hw a).2.1 ν
  refine (finAvg_mono h1).trans ?_
  rw [finAvg_const_mul]
  have hpair_eq : finAvg (fun a ↦ measurePairing (fun x ↦ (w a x) ^ 2) ν) =
      measurePairing (fun x ↦ finAvg (fun a ↦ (w a x) ^ 2)) ν :=
    finAvg_measurePairing (fun a ↦ (hw a).measurable.pow_const 2) (fun a ↦ by
      obtain ⟨M, hM⟩ := (hw a).2.1
      exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)
  rw [hpair_eq]
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hA₂ 0)
  have hmeas_avg : Measurable (fun x ↦ finAvg (fun a ↦ (w a x) ^ 2)) := by
    simp only [finAvg_def]
    exact (Finset.measurable_sum _ fun a _ ↦ (hw a).measurable.pow_const 2).div_const _
  have hle_avg : measurePairing (fun x ↦ finAvg (fun a ↦ (w a x) ^ 2)) ν ≤
      A₂ * ν.real Set.univ :=
    (measurePairing_mono hmeas_avg
      ⟨A₂, fun x ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hA₂ x⟩
      measurable_const ⟨A₂, fun _ ↦ by rw [abs_of_nonneg hA₂_nn]⟩ hA₂).trans_eq
      (by rw [measurePairing_apply, integral_const, smul_eq_mul, mul_comm])
  exact (mul_le_mul_of_nonneg_left hle_avg (by positivity)).trans_eq (by ring)

private lemma integrable_heatFlow_quad_and_mode_prod
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {w₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hw₀ : IsBoundedC2 w₀) (hw₀_nn : ∀ x, 0 ≤ w₀ x)
    {s₁ s₂ : ℝ≥0} {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable Z)
    {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z) :
    let vr : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ heatSemigroupApply (s₂ - r) w₀
    Integrable (fun p : ℝ≥0 × Ω ↦ Z p.2 * Real.exp (-measurePairing (vr p.1) (X p.1 p.2)) *
        ((1 / 2 : ℝ) * (measurePairing (fun x ↦ (vr p.1 x) ^ 2) (X p.1 p.2) +
          ∫ x, (∫ y, g (x, y) * vr p.1 x * vr p.1 y ∂(X p.1 p.2)) ∂(X p.1 p.2))))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) ∧
    Integrable (fun p : ℝ≥0 × Ω ↦ Z p.2 * Real.exp (-measurePairing (vr p.1) (X p.1 p.2)) *
        ((1 / 2 : ℝ) * modeQuadForm h (vr p.1) (X p.1 p.2)))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) := by
  dsimp only
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s₁ s₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  set vr : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦ heatSemigroupApply (s₂ - r) w₀
  obtain ⟨M₀, hM₀⟩ := hw₀.2.1
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM : ∀ x, |w₀ x| ≤ M := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  obtain ⟨M₂₀, hM₂₀⟩ := hw₀.2.2.2
  set M₂ := max M₂₀ 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
  have hM₂ : ∀ x, |Δ w₀ x| ≤ M₂ := fun x ↦ (hM₂₀ x).trans (le_max_left _ _)
  have hvr_c2 : ∀ r, IsBoundedC2 (vr r) := fun r ↦ isBoundedC2_heatSemigroupApply_of_c2 hw₀ (s₂ - r)
  have hvr_nn : ∀ r x, 0 ≤ vr r x := fun r x ↦ heatSemigroupApply_nonneg hw₀_nn (s₂ - r) x
  have hvr_bdd : ∀ r x, |vr r x| ≤ M := fun r x ↦ abs_heatSemigroupApply_le hM (s₂ - r) x
  have hvr_lip : ∀ r₁ r₂ x, |vr r₁ x - vr r₂ x| ≤ M₂ * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦
    (heatSemigroupApply_abs_sub_le hw₀ hM₂ (s₂ - r₁) (s₂ - r₂) x).trans
      (mul_le_mul_of_nonneg_left (abs_coe_tsub_sub_le s₂ r₁ r₂) hM₂_nn)
  have hh_bdd : ∀ i x, |h i x| ≤ Real.sqrt C_g := fun i x ↦ by
    have hsq : |h i x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]
      exact (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
    nlinarith [abs_nonneg (h i x), Real.sqrt_nonneg C_g]
  have h1_am : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ measurePairing (vr p.1) (X p.1 p.2))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous
      (fun r ↦ hX.stronglyMeasurable_measurePairing (hvr_c2 r).measurable ⟨M, hvr_bdd r⟩ r)
      (ae_continuous_measurePairing_of_lipschitz hX (fun r ↦ (hvr_c2 r).continuous) hvr_bdd hM₂_nn
        hvr_lip)
  have hsq_lip : ∀ r₁ r₂ x, |(vr r₁ x) ^ 2 - (vr r₂ x) ^ 2| ≤
      (2 * M * M₂) * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦ by
    rw [show (vr r₁ x) ^ 2 - (vr r₂ x) ^ 2 = (vr r₁ x - vr r₂ x) * (vr r₁ x + vr r₂ x) by ring,
      abs_mul]
    have hsum : |vr r₁ x + vr r₂ x| ≤ 2 * M :=
      (abs_add_le _ _).trans (by linarith [hvr_bdd r₁ x, hvr_bdd r₂ x])
    exact (mul_le_mul (hvr_lip r₁ r₂ x) hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2_am : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ measurePairing (fun x ↦ (vr p.1 x) ^ 2) (X p.1 p.2))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) :=
    aestronglyMeasurable_uncurry_of_ae_continuous
      (fun r ↦ hX.stronglyMeasurable_measurePairing ((hvr_c2 r).measurable.pow_const 2)
        ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hvr_bdd r x) 2⟩ r)
      (ae_continuous_measurePairing_of_lipschitz hX (fun r ↦ (hvr_c2 r).continuous.pow 2)
        (fun r x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hvr_bdd r x) 2)
        (by positivity) hsq_lip)
  have h3_am := aestronglyMeasurable_timeDep_cov hX hg (μt := nnvolume.restrict (Ioc s₁ s₂))
    (fun r ↦ (hvr_c2 r).continuous) hvr_bdd hM₂_nn hvr_lip
  have hmode_am : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ modeQuadForm h (vr p.1) (X p.1 p.2))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) := by
    simp only [modeQuadForm_def]
    refine h2_am.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_)
    have hhi_cont : ∀ r, Continuous (fun x ↦ h i x * vr r x) := fun r ↦
      (hh_c2 i).continuous.mul (hvr_c2 r).continuous
    have hhi_bdd : ∀ r x, |h i x * vr r x| ≤ Real.sqrt C_g * M := fun r x ↦ by
      rw [abs_mul]
      exact mul_le_mul (hh_bdd i x) (hvr_bdd r x) (abs_nonneg _) (Real.sqrt_nonneg _)
    have hhi_lip : ∀ r₁ r₂ x, |h i x * vr r₁ x - h i x * vr r₂ x| ≤
        (Real.sqrt C_g * M₂) * |(r₁ : ℝ) - (r₂ : ℝ)| := fun r₁ r₂ x ↦ by
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul (hh_bdd i x) (hvr_lip r₁ r₂ x) (abs_nonneg _) (Real.sqrt_nonneg _)
    exact (aestronglyMeasurable_uncurry_of_ae_continuous
      (fun r ↦ hX.stronglyMeasurable_measurePairing (hhi_cont r).measurable
        ⟨Real.sqrt C_g * M, hhi_bdd r⟩ r)
      (ae_continuous_measurePairing_of_lipschitz hX hhi_cont hhi_bdd
        (mul_nonneg (Real.sqrt_nonneg _) hM₂_nn) hhi_lip)).pow 2
  have hZexp_am : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ Z p.2 * Real.exp (-measurePairing (vr p.1) (X p.1 p.2)))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) :=
    (hZ_sm.comp_measurable measurable_snd).aestronglyMeasurable.mul
      (Real.continuous_exp.comp_aestronglyMeasurable h1_am.neg)
  have ⟨hY1, hY2⟩ := integrable_totalMass_and_sq_prod hX s₁ s₂
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦
      C_Z * ((1 / 2 : ℝ) * (M ^ 2 * ((X p.1 p.2).real Set.univ +
        C_g * ((X p.1 p.2).real Set.univ) ^ 2))))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) :=
    (((hY1.add (hY2.const_mul C_g)).const_mul (M ^ 2)).const_mul (1 / 2 : ℝ)).const_mul C_Z
  refine ⟨hdom.mono' (hZexp_am.mul ((h2_am.add h3_am).const_mul (1 / 2 : ℝ)))
    (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_),
    hdom.mono' (hZexp_am.mul (hmode_am.const_mul (1 / 2 : ℝ)))
    (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)⟩
  · have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hexp : Real.exp (-measurePairing (vr r) (X r ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg (hvr_nn r)))
    have h1 : |measurePairing (fun x ↦ (vr r x) ^ 2) (X r ω)| ≤ M ^ 2 * (X r ω).real Set.univ :=
      measurePairing_abs_le fun x ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hvr_bdd r x) 2
    have h2 := abs_integral_integral_cov_le hCg_nn hCg (X r ω) (hvr_bdd r)
    have hq : |measurePairing (fun x ↦ (vr r x) ^ 2) (X r ω) +
        ∫ x, (∫ y, g (x, y) * vr r x * vr r y ∂(X r ω)) ∂(X r ω)| ≤
        M ^ 2 * ((X r ω).real Set.univ + C_g * ((X r ω).real Set.univ) ^ 2) :=
      (abs_add_le _ _).trans (by linarith)
    exact (mul_le_mul (mul_le_mul (hCZ ω) hexp (Real.exp_pos _).le hCZ_nn)
      (mul_le_mul_of_nonneg_left hq (by norm_num)) (by positivity) (by positivity)).trans_eq
      (by ring)
  · have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have hmq_nn := modeQuadForm_nonneg h (vr r) (X r ω)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hmq_nn]
    have hexp : Real.exp (-measurePairing (vr r) (X r ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg (hvr_nn r)))
    have h1 : measurePairing (fun x ↦ (vr r x) ^ 2) (X r ω) ≤ M ^ 2 * (X r ω).real Set.univ :=
      (le_abs_self _).trans (measurePairing_abs_le fun x ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hvr_bdd r x) 2)
    have hY_nn : 0 ≤ (X r ω).real Set.univ := ENNReal.toReal_nonneg
    have hmq : modeQuadForm h (vr r) (X r ω) ≤
        M ^ 2 * ((X r ω).real Set.univ + C_g * ((X r ω).real Set.univ) ^ 2) :=
      (modeQuadForm_le (fun i ↦ (hh_c2 i).continuous) hsum_sq (hvr_c2 r).measurable
        ⟨M, hvr_bdd r⟩ (X r ω)).trans
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    exact (mul_le_mul (mul_le_mul (hCZ ω) hexp (Real.exp_pos _).le hCZ_nn)
      (mul_le_mul_of_nonneg_left hmq (by norm_num))
      (mul_nonneg (by norm_num) hmq_nn) (by positivity)).trans_eq (by ring)

private lemma sum_sq_measurePairing_eq_doubleIntegral {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * f x) ν) ^ 2 =
      ∫ x, (∫ y, (∑ i : Fin (N + 1), h i x * h i y) * f x * f y ∂ν) ∂ν := by
  obtain ⟨M, hM⟩ := hf.2.1
  have hM_nn : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hterm : ∀ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * f x) ν) ^ 2 =
      ∫ x, (∫ y, h i x * h i y * f x * f y ∂ν) ∂ν := fun i ↦ by
    rw [sq, measurePairing_apply, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  simp_rw [hterm]
  have hint_outer : ∀ i : Fin (N + 1),
      Integrable (fun x ↦ ∫ y, h i x * h i y * f x * f y ∂ν) ν := fun i ↦ by
    obtain ⟨B, hB⟩ := (hh_c2 i).2.1
    have hB_nn : 0 ≤ B := (abs_nonneg (h i 0)).trans (hB 0)
    have heq : (fun x ↦ ∫ y, h i x * h i y * f x * f y ∂ν) =
        fun x ↦ (h i x * f x) * ∫ y, h i y * f y ∂ν := by
      ext x; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [heq]
    exact ((integrable_const (B * M)).mono'
      ((hh_c2 i).continuous.mul hf.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
        exact mul_le_mul (hB x) (hM x) (abs_nonneg _) hB_nn)).mul_const _
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_outer i]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hint_inner : ∀ i : Fin (N + 1), Integrable (fun y ↦ h i x * h i y * f x * f y) ν := fun i ↦
    by
      obtain ⟨B, hB⟩ := (hh_c2 i).2.1
      have hB_nn : 0 ≤ B := (abs_nonneg (h i 0)).trans (hB 0)
      have hcont : Continuous (fun y ↦ h i x * h i y * f x * f y) :=
        (((hh_c2 i).continuous.const_mul (h i x)).mul_const (f x)).mul hf.continuous
      exact (integrable_const (B * B * M * M)).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (mul_le_mul (hB x) (hB y) (abs_nonneg _) hB_nn) (hM x)
            (abs_nonneg _) (by positivity)) (hM y) (abs_nonneg _) (by positivity))
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_inner i]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [Finset.sum_mul, Finset.sum_mul]

private lemma trotter_piece1_cov_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {α : Type*} [Fintype α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    (hw_nn : ∀ a x, 0 ≤ w a x)
    {A₂ : ℝ} (hA₂ : ∀ x, finAvg (fun a ↦ (w a x) ^ 2) ≤ A₂)
    {s₁ s₂ : ℝ≥0} {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable Z)
    {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z) :
    let vr : α → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun a r ↦ heatSemigroupApply (s₂ - r) (w a)
    |finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Z ω *
        Real.exp (-measurePairing (vr a r) (X r ω)) *
        ((1 / 2 : ℝ) * (measurePairing (fun x ↦ (vr a r x) ^ 2) (X r ω) +
          ∫ x, (∫ y, g (x, y) * vr a r x * vr a r y ∂(X r ω)) ∂(X r ω))) ∂P) ∂nnvolume) -
      finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Z ω *
        Real.exp (-measurePairing (vr a r) (X r ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) ∂P) ∂nnvolume)| ≤
      (1 / 2 : ℝ) * C_Z * A₂ * covApproxErr g h X P s₁ s₂ := by
  dsimp only
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s₁ s₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  set vr : α → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun a r ↦ heatSemigroupApply (s₂ - r) (w a)
  let Φ₁ : α → ℝ≥0 → Ω → ℝ := fun a r ω ↦ Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) *
    ((1 / 2 : ℝ) * (measurePairing (fun x ↦ (vr a r x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * vr a r x * vr a r y ∂(X r ω)) ∂(X r ω)))
  let Φ₂ : α → ℝ≥0 → Ω → ℝ := fun a r ω ↦ Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) *
    ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω))
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hA₂ 0)
  have hprod : ∀ a, Integrable (fun p : ℝ≥0 × Ω ↦ Φ₁ a p.1 p.2)
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) ∧
      Integrable (fun p : ℝ≥0 × Ω ↦ Φ₂ a p.1 p.2)
        ((nnvolume.restrict (Ioc s₁ s₂)).prod P) := fun a ↦
    integrable_heatFlow_quad_and_mode_prod hX hg hCg_nn hCg hh_c2 hsum_sq (hw a) (hw_nn a) hZ_sm
      hCZ_nn hCZ
  let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ |g p - ∑ i : Fin (N + 1), h i p.1 * h i p.2|
  have hh_bdd : ∀ i x, |h i x| ≤ Real.sqrt C_g := fun i x ↦ by
    have hsq : |h i x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]
      exact (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
    nlinarith [abs_nonneg (h i x), Real.sqrt_nonneg C_g]
  have hK_cont : Continuous K :=
    continuous_abs.comp (hg.1.sub (continuous_finsetSum _ fun i _ ↦
      ((hh_c2 i).continuous.comp continuous_fst).mul ((hh_c2 i).continuous.comp continuous_snd)))
  set BK : ℝ := C_g + ((N + 1 : ℕ) : ℝ) * C_g
  have hBK_nn : 0 ≤ BK := by dsimp only [BK]; positivity
  have hBK : ∀ p, |K p| ≤ BK := fun p ↦ by
    rw [abs_abs]
    refine (abs_sub _ _).trans (add_le_add (hCg p) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ i : Fin (N + 1), |h i p.1 * h i p.2| ≤ C_g := fun i ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hh_bdd i p.1) (hh_bdd i p.2) (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hCg_nn)
    exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp)
  have hK_prod : Integrable (fun p : ℝ≥0 × Ω ↦ ∫ x, (∫ y, K (x, y) ∂(X p.1 p.2)) ∂(X p.1 p.2))
      ((nnvolume.restrict (Ioc s₁ s₂)).prod P) :=
    hX.integrable_doubleIntegral_prod hK_cont ⟨BK, hBK⟩ s₁ s₂
  have hstep1 :
      finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Φ₁ a r ω ∂P) ∂nnvolume) -
        finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Φ₂ a r ω ∂P) ∂nnvolume) =
      ∫ r in Ioc s₁ s₂, finAvg (fun a ↦ (∫ ω, Φ₁ a r ω ∂P) - ∫ ω, Φ₂ a r ω ∂P) ∂nnvolume := by
    rw [← finAvg_sub]
    have hsub_r : ∀ a, (∫ r in Ioc s₁ s₂, (∫ ω, Φ₁ a r ω ∂P) ∂nnvolume) -
        (∫ r in Ioc s₁ s₂, (∫ ω, Φ₂ a r ω ∂P) ∂nnvolume) =
        ∫ r in Ioc s₁ s₂, ((∫ ω, Φ₁ a r ω ∂P) - ∫ ω, Φ₂ a r ω ∂P) ∂nnvolume := fun a ↦
      (integral_sub (hprod a).1.integral_prod_left (hprod a).2.integral_prod_left).symm
    simp_rw [hsub_r]
    exact finAvg_integral fun a ↦ (hprod a).1.integral_prod_left.sub (hprod a).2.integral_prod_left
  change |finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Φ₁ a r ω ∂P) ∂nnvolume) -
      finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Φ₂ a r ω ∂P) ∂nnvolume)| ≤ _
  rw [hstep1, covApproxErr_def, ← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
    (hK_prod.integral_prod_left.const_mul ((1 / 2 : ℝ) * C_Z * A₂)) ?_)
  have hae1 : ∀ a, ∀ᵐ r ∂(nnvolume.restrict (Ioc s₁ s₂)),
      Integrable (fun ω ↦ Φ₁ a r ω) P ∧ Integrable (fun ω ↦ Φ₂ a r ω) P := fun a ↦
    ((integrable_prod_iff (hprod a).1.aestronglyMeasurable).mp (hprod a).1).1.and
      ((integrable_prod_iff (hprod a).2.aestronglyMeasurable).mp (hprod a).2).1
  have hae_all : ∀ᵐ r ∂(nnvolume.restrict (Ioc s₁ s₂)),
      (∀ a, Integrable (fun ω ↦ Φ₁ a r ω) P ∧ Integrable (fun ω ↦ Φ₂ a r ω) P) ∧
      Integrable (fun ω ↦ ∫ x, (∫ y, K (x, y) ∂(X r ω)) ∂(X r ω)) P :=
    (ae_all_iff.mpr hae1).and
      ((integrable_prod_iff hK_prod.aestronglyMeasurable).mp hK_prod).1
  filter_upwards [hae_all] with r ⟨hr_int, hK_r_int⟩
  have hpull_ω : finAvg (fun a ↦ (∫ ω, Φ₁ a r ω ∂P) - ∫ ω, Φ₂ a r ω ∂P) =
      ∫ ω, finAvg (fun a ↦ Φ₁ a r ω - Φ₂ a r ω) ∂P := by
    have hsub_ω : ∀ a, (∫ ω, Φ₁ a r ω ∂P) - (∫ ω, Φ₂ a r ω ∂P) =
        ∫ ω, (Φ₁ a r ω - Φ₂ a r ω) ∂P := fun a ↦ (integral_sub (hr_int a).1 (hr_int a).2).symm
    simp_rw [hsub_ω]
    exact finAvg_integral fun a ↦ (hr_int a).1.sub (hr_int a).2
  rw [hpull_ω, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hK_r_int.const_mul ((1 / 2 : ℝ) * C_Z * A₂))
    (ae_of_all _ fun ω ↦ ?_)
  have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
  rw [Real.norm_eq_abs]
  refine (abs_finAvg_le _).trans ?_
  have hvr_c2 : ∀ a, IsBoundedC2 (vr a r) := fun a ↦
    isBoundedC2_heatSemigroupApply_of_c2 (hw a) (s₂ - r)
  have hvr_nn : ∀ a x, 0 ≤ vr a r x := fun a x ↦ heatSemigroupApply_nonneg (hw_nn a) (s₂ - r) x
  have hvr_A₂ : ∀ x, finAvg (fun a ↦ (vr a r x) ^ 2) ≤ A₂ := fun x ↦ by
    have hle : ∀ a, (vr a r x) ^ 2 ≤ heatSemigroupApply (s₂ - r) (fun y ↦ (w a y) ^ 2) x := fun a ↦
      sq_heatSemigroupApply_le (hw a).measurable (hw a).2.1 (s₂ - r) x
    refine (finAvg_mono hle).trans ?_
    rw [finAvg_heatSemigroupApply (fun a ↦ (hw a).measurable.pow_const 2) (fun a ↦ by
      obtain ⟨M, hM⟩ := (hw a).2.1
      exact ⟨M ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2⟩)]
    have hmeas_avg : Measurable (fun y ↦ finAvg (fun a ↦ (w a y) ^ 2)) := by
      simp only [finAvg_def]
      exact (Finset.measurable_sum _ fun a _ ↦ (hw a).measurable.pow_const 2).div_const _
    exact (heatSemigroupApply_mono hmeas_avg
      ⟨A₂, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hA₂ y⟩
      measurable_const ⟨A₂, fun _ ↦ by rw [abs_of_nonneg hA₂_nn]⟩ hA₂ (s₂ - r) x).trans_eq
      (heatSemigroupApply_const (s₂ - r) A₂ x)
  have hint_K_a : ∀ a,
      (∀ x, Integrable (fun y ↦ K (x, y) * (vr a r x * vr a r y)) (X r ω)) ∧
      Integrable (fun x ↦ ∫ y, K (x, y) * (vr a r x * vr a r y) ∂(X r ω)) (X r ω) := fun a ↦ by
    obtain ⟨M, hM⟩ := (hvr_c2 a).2.1
    have hM_nn : 0 ≤ M := (abs_nonneg (vr a r 0)).trans (hM 0)
    exact integrable_doubleIntegral_of_continuous_bdd
      (F := fun p ↦ K p * (vr a r p.1 * vr a r p.2))
      (hK_cont.mul (((hvr_c2 a).continuous.comp continuous_fst).mul
        ((hvr_c2 a).continuous.comp continuous_snd)))
      (B := BK * (M * M)) (fun p ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hBK p) (mul_le_mul (hM p.1) (hM p.2) (abs_nonneg _) hM_nn)
          (by positivity) hBK_nn) (X r ω)
  have hpt_a : ∀ a, |Φ₁ a r ω - Φ₂ a r ω| ≤
      (1 / 2 : ℝ) * C_Z * ∫ x, (∫ y, K (x, y) * (vr a r x * vr a r y) ∂(X r ω)) ∂(X r ω) :=
    fun a ↦ by
      obtain ⟨M, hM⟩ := (hvr_c2 a).2.1
      have hM_nn : 0 ≤ M := (abs_nonneg (vr a r 0)).trans (hM 0)
      have hdiff_eq : Φ₁ a r ω - Φ₂ a r ω =
          Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) * (1 / 2 : ℝ) *
            ((∫ x, (∫ y, g (x, y) * vr a r x * vr a r y ∂(X r ω)) ∂(X r ω)) -
              ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * vr a r x) (X r ω)) ^ 2) := by
        dsimp only [Φ₁, Φ₂]; rw [modeQuadForm_def]; ring
      rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hexp : Real.exp (-measurePairing (vr a r) (X r ω)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg (hvr_nn a)))
      have hcov_diff :
          |(∫ x, (∫ y, g (x, y) * vr a r x * vr a r y ∂(X r ω)) ∂(X r ω)) -
            ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * vr a r x) (X r ω)) ^ 2| ≤
          ∫ x, (∫ y, K (x, y) * (vr a r x * vr a r y) ∂(X r ω)) ∂(X r ω) := by
        rw [sum_sq_measurePairing_eq_doubleIntegral hh_c2 (hvr_c2 a) (X r ω)]
        have hg_int := integrable_doubleIntegral_of_continuous_bdd
          (F := fun p ↦ g p * vr a r p.1 * vr a r p.2)
          ((hg.1.mul ((hvr_c2 a).continuous.comp continuous_fst)).mul
            ((hvr_c2 a).continuous.comp continuous_snd))
          (B := C_g * M * M) (fun p ↦ by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hCg p) (hM p.1) (abs_nonneg _) hCg_nn)
              (hM p.2) (abs_nonneg _) (by positivity)) (X r ω)
        have hh_int := integrable_doubleIntegral_of_continuous_bdd
          (F := fun p ↦ (∑ i : Fin (N + 1), h i p.1 * h i p.2) * vr a r p.1 * vr a r p.2)
          (((continuous_finsetSum _ fun i _ ↦
            ((hh_c2 i).continuous.comp continuous_fst).mul
              ((hh_c2 i).continuous.comp continuous_snd)).mul
            ((hvr_c2 a).continuous.comp continuous_fst)).mul
            ((hvr_c2 a).continuous.comp continuous_snd))
          (B := ((N + 1 : ℕ) : ℝ) * C_g * M * M) (fun p ↦ by
            rw [abs_mul, abs_mul]
            have hterm : ∀ i : Fin (N + 1), |h i p.1 * h i p.2| ≤ C_g := fun i ↦ by
              rw [abs_mul]
              exact (mul_le_mul (hh_bdd i p.1) (hh_bdd i p.2) (abs_nonneg _)
                (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hCg_nn)
            have hsum_le : |∑ i : Fin (N + 1), h i p.1 * h i p.2| ≤ ((N + 1 : ℕ) : ℝ) * C_g :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp))
            exact mul_le_mul (mul_le_mul hsum_le (hM p.1) (abs_nonneg _) (by positivity))
              (hM p.2) (abs_nonneg _) (by positivity)) (X r ω)
        rw [← integral_sub hg_int.2 hh_int.2]
        refine Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (hint_K_a a).2
          (ae_of_all _ fun x ↦ ?_)
        rw [← integral_sub (hg_int.1 x) (hh_int.1 x)]
        refine norm_integral_le_of_norm_le ((hint_K_a a).1 x) (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, show g (x, y) * vr a r x * vr a r y -
          (∑ i : Fin (N + 1), h i x * h i y) * vr a r x * vr a r y =
          (g (x, y) - ∑ i : Fin (N + 1), h i x * h i y) * (vr a r x * vr a r y) by ring,
          abs_mul, abs_of_nonneg (mul_nonneg (hvr_nn a x) (hvr_nn a y))]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul (hCZ ω) hexp (Real.exp_pos _).le hCZ_nn) (by norm_num)) hcov_diff
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (finAvg_mono hpt_a).trans ?_
  rw [finAvg_const_mul, finAvg_integral fun a ↦ (hint_K_a a).2]
  have hK_plain := integrable_doubleIntegral_of_continuous_bdd hK_cont hBK (X r ω)
  have houter_le : ∫ x, finAvg (fun a ↦ ∫ y, K (x, y) * (vr a r x * vr a r y) ∂(X r ω)) ∂(X r ω) ≤
      A₂ * ∫ x, (∫ y, K (x, y) ∂(X r ω)) ∂(X r ω) := by
    rw [← integral_const_mul]
    have hfin_int : Integrable (fun x ↦
        finAvg (fun a ↦ ∫ y, K (x, y) * (vr a r x * vr a r y) ∂(X r ω))) (X r ω) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum _ fun a _ ↦ (hint_K_a a).2).div_const _
    refine integral_mono hfin_int (hK_plain.2.const_mul A₂) fun x ↦ ?_
    rw [finAvg_integral fun a ↦ (hint_K_a a).1 x, ← integral_const_mul]
    have hfin_in : Integrable
        (fun y ↦ finAvg (fun a ↦ K (x, y) * (vr a r x * vr a r y))) (X r ω) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum _ fun a _ ↦ (hint_K_a a).1 x).div_const _
    refine integral_mono hfin_in ((hK_plain.1 x).const_mul A₂) fun y ↦ ?_
    rw [finAvg_const_mul]
    have hprod_le : finAvg (fun a ↦ vr a r x * vr a r y) ≤ A₂ := by
      have ham : ∀ a, vr a r x * vr a r y ≤ (1 / 2 : ℝ) * ((vr a r x) ^ 2 + (vr a r y) ^ 2) :=
        fun a ↦ by nlinarith [sq_nonneg (vr a r x - vr a r y)]
      refine (finAvg_mono ham).trans ?_
      rw [finAvg_const_mul, finAvg_add]
      linarith [hvr_A₂ x, hvr_A₂ y]
    rw [mul_comm A₂]
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left houter_le (by positivity)).trans_eq (by ring)

private noncomputable def freezeSliceConst (N : ℕ) (C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K d₀ : ℝ) : ℝ :=
  (1 + C_g * K) * Real.sqrt (K ^ 2 * A₄) *
      Real.sqrt (2 * K ^ 2 * L₂ * d₀ ^ 2 +
        4 * A₂ * (Y₀ + C_g * E₂) * d₀ + 4 * L₂ * E₂ * d₀ ^ 2) +
    2 * K * (1 + C_g * K) * Real.sqrt (L₂ * A₂) * d₀ +
    Real.sqrt (A₄ * (Y₀ + C_g * E₂) * d₀) + (A₂ + L₂ + 1 + G₄) * Y₀ * d₀ +
    ((N + 1 : ℕ) : ℝ) * Real.sqrt (4 * C_g * K ^ 2 * A₂) *
      Real.sqrt (2 * (C_g * A₂) * (Y₀ + C_g * E₂) * d₀ +
        2 * (3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂) * E₂ * d₀ ^ 2)

private lemma trotter_piece2_freeze_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g B₁ B₂ : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁) (hB₂ : ∀ i x, |Δ (h i) x| ≤ B₂)
    {α : Type*} [Fintype α] [Nonempty α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    (hw_nn : ∀ a x, 0 ≤ w a x)
    {A₂ A₄ G₄ L₂ : ℝ}
    (hA₂ : ∀ x, finAvg (fun a ↦ (w a x) ^ 2) ≤ A₂)
    (hA₄ : ∀ x, finAvg (fun a ↦ (w a x) ^ 4) ≤ A₄)
    (hG₄ : ∀ x, finAvg (fun a ↦ ‖fderiv ℝ (w a) x‖ ^ 4) ≤ G₄)
    (hL₂ : ∀ x, finAvg (fun a ↦ (Δ (w a) x) ^ 2) ≤ L₂)
    {a₀ s₁ s₂ b : ℝ≥0} (ha₀s₁ : a₀ ≤ s₁) (hs₁s₂ : s₁ ≤ s₂) (hs₂b : s₂ ≤ b)
    {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable Z) {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    {S : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hS_int : Integrable (fun ω ↦ S ω + C_g * (S ω) ^ 2) P)
    (hle_S : ∀ᵐ ω ∂P, ∀ r ∈ Icc a₀ b, (X r ω).real Set.univ ≤ S ω)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hle_K : ∀ᵐ ω ∂P, ω ∈ E → ∀ r ∈ Icc a₀ b, (X r ω).real Set.univ ≤ K) :
    let vr : α → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun a r ↦ heatSemigroupApply (s₂ - r) (w a)
    let v : α → EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ heatSemigroupApply (s₂ - s₁) (w a)
    let d₀ : ℝ := (s₂ : ℝ) - (s₁ : ℝ)
    let E₂ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
    let Y₀ := μ.real Set.univ
    |finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Z ω *
        Real.exp (-measurePairing (vr a r) (X r ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) ∂P) ∂nnvolume) -
      finAvg (fun a ↦ d₀ * ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P)| ≤
      (1 / 2 : ℝ) * C_Z * d₀ *
        (freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K d₀ +
          2 * A₂ * ∫ ω in Eᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) := by
  intro vr v d₀ E₂ Y₀
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc s₁ s₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hd₀_nn : 0 ≤ d₀ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs₁s₂)
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hA₂ 0)
  have hprod : ∀ a,
      Integrable (fun p : ℝ≥0 × Ω ↦ Z p.2 * Real.exp (-measurePairing (vr a p.1) (X p.1 p.2)) *
          ((1 / 2 : ℝ) * modeQuadForm h (vr a p.1) (X p.1 p.2)))
        ((nnvolume.restrict (Ioc s₁ s₂)).prod P) := fun a ↦
    (integrable_heatFlow_quad_and_mode_prod hX hg hCg_nn hCg hh_c2 hsum_sq (hw a) (hw_nn a) hZ_sm
      hCZ_nn hCZ).2
  have hv_suite : ∀ a,
      Integrable (fun ω ↦ modeQuadForm h (v a) (X s₁ ω)) P ∧
      Integrable (fun ω ↦ Real.exp (-measurePairing (v a) (X s₁ ω)) *
        modeQuadForm h (v a) (X s₁ ω)) P := fun a ↦
    integrable_modeQuadForm_suite hX hCg_nn hh_c2 hsum_sq s₁
      (isBoundedC2_heatSemigroupApply_of_c2 (hw a) (s₂ - s₁))
      (heatSemigroupApply_nonneg (hw_nn a) (s₂ - s₁))
  have hv_int_ω : ∀ a, Integrable (fun ω ↦ Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
      ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω))) P := fun a ↦ by
    have hmul := ((hv_suite a).2.const_mul (1 / 2 : ℝ)).bdd_mul hZ_sm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hCZ ω)
    refine hmul.congr (ae_of_all _ fun ω ↦ ?_); ring
  have hconst_r : ∀ a, d₀ * ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P =
      ∫ _ in Ioc s₁ s₂, (∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P) ∂nnvolume := fun a ↦ by
    rw [setIntegral_const, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub hs₁s₂, smul_eq_mul]
  simp_rw [hconst_r]
  rw [← finAvg_sub]
  have hsub_r : ∀ a,
      (∫ r in Ioc s₁ s₂, (∫ ω, Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) ∂P) ∂nnvolume) -
      (∫ _ in Ioc s₁ s₂, (∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P) ∂nnvolume) =
      ∫ r in Ioc s₁ s₂, ((∫ ω, Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) *
          ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) ∂P) -
        (∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
          ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P)) ∂nnvolume := fun a ↦
    (integral_sub (hprod a).integral_prod_left (integrable_const _)).symm
  simp_rw [hsub_r]
  have hdiff_r_int : ∀ a, Integrable (fun r ↦ (∫ ω, Z ω *
      Real.exp (-measurePairing (vr a r) (X r ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) ∂P) -
      (∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P)) (nnvolume.restrict (Ioc s₁ s₂)) :=
    fun a ↦ (hprod a).integral_prod_left.sub (integrable_const _)
  rw [finAvg_integral hdiff_r_int]
  set B_const : ℝ := (1 / 2 : ℝ) * C_Z *
    (freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K d₀ +
      2 * A₂ * ∫ ω in Eᶜ, (S ω + C_g * (S ω) ^ 2) ∂P)
  have hRHS_eq : (1 / 2 : ℝ) * C_Z * d₀ *
      (freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K d₀ +
        2 * A₂ * ∫ ω in Eᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) =
      ∫ _ in Ioc s₁ s₂, B_const ∂nnvolume := by
    rw [setIntegral_const, Measure.real_def, TauCeti.nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub hs₁s₂, smul_eq_mul]; dsimp only [B_const, d₀]; ring
  rw [hRHS_eq]
  refine Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le (integrable_const B_const) ?_
  have hae_int : ∀ᵐ r ∂(nnvolume.restrict (Ioc s₁ s₂)), r ∈ Ioc s₁ s₂ ∧
      ∀ a, Integrable (fun ω ↦ Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω))) P :=
    (ae_restrict_mem measurableSet_Ioc).and
      (ae_all_iff.mpr fun a ↦ ((integrable_prod_iff (hprod a).aestronglyMeasurable).mp
        (hprod a)).1)
  filter_upwards [hae_int] with r ⟨hr_mem, hr_int⟩
  have hs₁r : s₁ ≤ r := hr_mem.1.le
  have hrs₂ : r ≤ s₂ := hr_mem.2
  have hvr_suite : ∀ a,
      Integrable (fun ω ↦ modeQuadForm h (vr a r) (X r ω)) P ∧
      Integrable (fun ω ↦ Real.exp (-measurePairing (vr a r) (X r ω)) *
        modeQuadForm h (vr a r) (X r ω)) P := fun a ↦
    integrable_modeQuadForm_suite hX hCg_nn hh_c2 hsum_sq r
      (isBoundedC2_heatSemigroupApply_of_c2 (hw a) (s₂ - r))
      (heatSemigroupApply_nonneg (hw_nn a) (s₂ - r))
  rw [Real.norm_eq_abs]
  refine (abs_finAvg_le _).trans ?_
  have hpt_a : ∀ a,
      |(∫ ω, Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) *
          ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) ∂P) -
        (∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
          ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P)| ≤
      (1 / 2 : ℝ) * C_Z * ∫ ω,
        |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P :=
    fun a ↦ by
      rw [← integral_sub (hr_int a) (hv_int_ω a), ← integral_const_mul]
      have habs_int : Integrable (fun ω ↦
          |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
            Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)|) P :=
        ((hvr_suite a).2.sub (hv_suite a).2).norm
      refine Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
        (habs_int.const_mul ((1 / 2 : ℝ) * C_Z)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, show
        Z ω * Real.exp (-measurePairing (vr a r) (X r ω)) *
            ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) -
          Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
            ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) =
        (1 / 2 : ℝ) * Z ω *
          (Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
            Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hCZ ω) (by norm_num)) (abs_nonneg _)
  refine (finAvg_mono hpt_a).trans ?_
  rw [finAvg_const_mul]
  have hsplit : ∀ a,
      ∫ ω, |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P =
      (∫ ω in E, |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P) +
      (∫ ω in Eᶜ, |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P) :=
    fun a ↦ (integral_add_compl hE ((hvr_suite a).2.sub (hv_suite a).2).norm).symm
  simp_rw [hsplit]
  rw [finAvg_add]
  have hE_part : finAvg (fun a ↦ ∫ ω in E,
      |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
        Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P) ≤
      freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K d₀ :=
    hX.trotter_freeze_slice_le hg hCg_nn hCg hh_c2 hsum_sq hB₁ hB₂ hw hw_nn hA₂ hA₄ hG₄ hL₂
      hs₁r hrs₂ hs₂b hE hK_nn (by
        filter_upwards [hle_K] with ω hω hmem
        exact ⟨hω hmem r ⟨ha₀s₁.trans hs₁r, hrs₂.trans hs₂b⟩,
          hω hmem s₁ ⟨ha₀s₁, hs₁s₂.trans hs₂b⟩⟩)
  have hEc_part : finAvg (fun a ↦ ∫ ω in Eᶜ,
      |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
        Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P) ≤
      2 * A₂ * ∫ ω in Eᶜ, (S ω + C_g * (S ω) ^ 2) ∂P := by
    have hle_a : ∀ a, ∫ ω in Eᶜ,
        |Real.exp (-measurePairing (vr a r) (X r ω)) * modeQuadForm h (vr a r) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P ≤
        ∫ ω in Eᶜ, (modeQuadForm h (vr a r) (X r ω) + modeQuadForm h (v a) (X s₁ ω)) ∂P :=
      fun a ↦ by
        refine integral_mono (((hvr_suite a).2.sub (hv_suite a).2).norm.restrict)
          (((hvr_suite a).1.add (hv_suite a).1).restrict) fun ω ↦ ?_
        have hexp1 : Real.exp (-measurePairing (vr a r) (X r ω)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (measurePairing_nonneg (heatSemigroupApply_nonneg (hw_nn a) (s₂ - r))))
        have hexp2 : Real.exp (-measurePairing (v a) (X s₁ ω)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (measurePairing_nonneg (heatSemigroupApply_nonneg (hw_nn a) (s₂ - s₁))))
        have hq1 := modeQuadForm_nonneg h (vr a r) (X r ω)
        have hq2 := modeQuadForm_nonneg h (v a) (X s₁ ω)
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hq1)]; nlinarith
        · rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hq2)]; nlinarith
    refine (finAvg_mono hle_a).trans ?_
    have hsum_int : ∀ a, Integrable
        (fun ω ↦ modeQuadForm h (vr a r) (X r ω) + modeQuadForm h (v a) (X s₁ ω))
        (P.restrict Eᶜ) := fun a ↦ ((hvr_suite a).1.add (hv_suite a).1).restrict
    rw [finAvg_integral hsum_int, ← integral_const_mul]
    have havg_int : Integrable (fun ω ↦
        finAvg (fun a ↦ modeQuadForm h (vr a r) (X r ω) + modeQuadForm h (v a) (X s₁ ω)))
        (P.restrict Eᶜ) := by
      simp only [finAvg_def]; exact (integrable_finsetSum _ fun a _ ↦ hsum_int a).div_const _
    refine integral_mono_ae havg_int (hS_int.restrict.const_mul (2 * A₂)) ?_
    have hvr_bds := finAvg_heatSemigroupApply_bounds hw hA₂ hA₄ hG₄ hL₂ (s₂ - r)
    have hv_bds := finAvg_heatSemigroupApply_bounds hw hA₂ hA₄ hG₄ hL₂ (s₂ - s₁)
    filter_upwards [ae_restrict_of_ae hle_S] with ω hω
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have : IsFiniteMeasure (X s₁ ω) := hX.2.2.1 s₁ ω
    rw [finAvg_add]
    have h1 := finAvg_modeQuadForm_le (fun i ↦ (hh_c2 i).continuous) hsum_sq hvr_bds.1 hvr_bds.2.1
      (X r ω)
    have h2 := finAvg_modeQuadForm_le (fun i ↦ (hh_c2 i).continuous) hsum_sq hv_bds.1 hv_bds.2.1
      (X s₁ ω)
    have hYr : (X r ω).real Set.univ ≤ S ω := hω r ⟨ha₀s₁.trans hs₁r, hrs₂.trans hs₂b⟩
    have hYs : (X s₁ ω).real Set.univ ≤ S ω := hω s₁ ⟨ha₀s₁, hs₁s₂.trans hs₂b⟩
    have hYr_sq : ((X r ω).real Set.univ) ^ 2 ≤ (S ω) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hYr 2
    have hYs_sq : ((X s₁ ω).real Set.univ) ^ 2 ≤ (S ω) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hYs 2
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hYr (mul_le_mul_of_nonneg_left hYr_sq hCg_nn))
      hA₂_nn,
      mul_le_mul_of_nonneg_left (add_le_add hYs (mul_le_mul_of_nonneg_left hYs_sq hCg_nn)) hA₂_nn]
  exact mul_le_mul_of_nonneg_left (add_le_add hE_part hEc_part) (by positivity)

private noncomputable def dualPreciseConst (N : ℕ) (C_g A₄ K δ : ℝ) : ℝ :=
  ((1 / 6 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) * C_g * Real.sqrt C_g * Real.sqrt δ * K ^ 2 +
    (δ / 4) * (1 + K / 2 + 2 * C_g * K + C_g * K ^ 2)) * (K * (1 + A₄))

private lemma trotter_piece3_dual_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    {α : Type*} [Fintype α] [Nonempty α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    (hw_nn : ∀ a x, 0 ≤ w a x)
    {A₂ A₄ G₄ L₂ : ℝ}
    (hA₂ : ∀ x, finAvg (fun a ↦ (w a x) ^ 2) ≤ A₂)
    (hA₄ : ∀ x, finAvg (fun a ↦ (w a x) ^ 4) ≤ A₄)
    (hG₄ : ∀ x, finAvg (fun a ↦ ‖fderiv ℝ (w a) x‖ ^ 4) ≤ G₄)
    (hL₂ : ∀ x, finAvg (fun a ↦ (Δ (w a) x) ^ 2) ≤ L₂)
    {a₀ s₁ b : ℝ≥0} (ha₀s₁ : a₀ ≤ s₁) (hs₁b : s₁ ≤ b)
    {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable Z) {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    {S : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hS_int : Integrable (fun ω ↦ S ω + C_g * (S ω) ^ 2) P)
    (hle_S : ∀ᵐ ω ∂P, ∀ r ∈ Icc a₀ b, (X r ω).real Set.univ ≤ S ω)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hle_K : ∀ᵐ ω ∂P, ω ∈ E → ∀ r ∈ Icc a₀ b, (X r ω).real Set.univ ≤ K) :
    let v : α → EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ heatSemigroupApply δ (w a)
    |finAvg (fun a ↦ finAvg (fun ξ₀ : ModeStep N ↦
        ∫ ω, Z ω * Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω)) ∂P)) -
      finAvg (fun a ↦ ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) ∂P) -
      finAvg (fun a ↦ (δ : ℝ) * ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P)| ≤
      C_Z * (δ : ℝ) * (dualPreciseConst N C_g A₄ K (δ : ℝ) +
        A₂ * ∫ ω in Eᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) := by
  dsimp only
  have : IsProbabilityMeasure P := hX.1
  set v : α → EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ heatSemigroupApply δ (w a)
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hA₂ 0)
  have hA₄_nn : 0 ≤ A₄ := (finAvg_nonneg fun _ ↦ by positivity).trans (hA₄ 0)
  have hv_bds := finAvg_heatSemigroupApply_bounds hw hA₂ hA₄ hG₄ hL₂ δ
  have hZexp_int : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), IsBoundedC2 f → (∀ x, 0 ≤ f x) →
      Integrable (fun ω ↦ Z ω * Real.exp (-measurePairing f (X s₁ ω))) P := fun f hf hf_nn ↦
    (integrable_const C_Z).mono'
      (hZ_sm.aestronglyMeasurable.mul (Real.continuous_exp.comp_aestronglyMeasurable
        (hX.stronglyMeasurable_measurePairing hf.measurable hf.2.1 s₁
          ).aestronglyMeasurable.neg))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (hCZ ω) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (measurePairing_nonneg hf_nn))) (Real.exp_pos _).le hCZ_nn).trans (by linarith))
  have hv_suite : ∀ a,
      Integrable (fun ω ↦ modeQuadForm h (v a) (X s₁ ω)) P ∧
      Integrable (fun ω ↦ Real.exp (-measurePairing (v a) (X s₁ ω)) *
        modeQuadForm h (v a) (X s₁ ω)) P := fun a ↦
    integrable_modeQuadForm_suite hX hCg_nn hh_c2 hsum_sq s₁ (hv_bds.1 a)
      (heatSemigroupApply_nonneg (hw_nn a) δ)
  have hvQ_int : ∀ a, Integrable (fun ω ↦ Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
      ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω))) P := fun a ↦ by
    have hmul := ((hv_suite a).2.const_mul (1 / 2 : ℝ)).bdd_mul hZ_sm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hCZ ω)
    refine hmul.congr (ae_of_all _ fun ω ↦ ?_); ring
  let Err : α → Ω → ℝ := fun a ω ↦
    finAvg (fun ξ₀ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω))) -
      Real.exp (-measurePairing (v a) (X s₁ ω)) -
      ((δ : ℝ) / 2) * Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)
  have hErr_int : ∀ a, Integrable (Err a) P := fun a ↦ by
    have h1 : Integrable (fun ω ↦ finAvg (fun ξ₀ : ModeStep N ↦
        Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω)))) P := by
      simp only [finAvg_def]
      refine (integrable_finsetSum _ fun ξ₀ _ ↦ ?_).div_const _
      have hd := dualStep_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall (hw a) (hw_nn a) ξ₀
      exact (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hX.stronglyMeasurable_measurePairing hd.2.measurable hd.2.2.1 s₁
            ).aestronglyMeasurable.neg)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg hd.1)))
    have h2 : Integrable (fun ω ↦ Real.exp (-measurePairing (v a) (X s₁ ω))) P :=
      (integrable_const (1 : ℝ)).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hX.stronglyMeasurable_measurePairing (hv_bds.1 a).measurable (hv_bds.1 a).2.1 s₁
            ).aestronglyMeasurable.neg)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (measurePairing_nonneg (heatSemigroupApply_nonneg (hw_nn a) δ))))
    have h3 : Integrable (fun ω ↦ ((δ : ℝ) / 2) *
        Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)) P :=
      ((hv_suite a).2.const_mul ((δ : ℝ) / 2)).congr (ae_of_all _ fun ω ↦ by ring)
    exact (h1.sub h2).sub h3
  have hcombine :
      finAvg (fun a ↦ finAvg (fun ξ₀ : ModeStep N ↦
          ∫ ω, Z ω * Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω)) ∂P)) -
        finAvg (fun a ↦ ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) ∂P) -
        finAvg (fun a ↦ (δ : ℝ) * ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
          ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P) =
      finAvg (fun a ↦ ∫ ω, Z ω * Err a ω ∂P) := by
    rw [← finAvg_sub, ← finAvg_sub]
    congr 1; ext a
    rw [finAvg_integral fun ξ₀ ↦ by
      have hd := dualStep_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall (hw a) (hw_nn a) ξ₀
      exact hZexp_int _ hd.2 hd.1]
    have h1_int : Integrable (fun ω ↦ finAvg (fun ξ₀ : ModeStep N ↦
        Z ω * Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω)))) P := by
      simp only [finAvg_def]
      exact (integrable_finsetSum _ fun ξ₀ _ ↦ by
        have hd := dualStep_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall (hw a) (hw_nn a) ξ₀
        exact hZexp_int _ hd.2 hd.1).div_const _
    have h2_int := hZexp_int (v a) (hv_bds.1 a) (heatSemigroupApply_nonneg (hw_nn a) δ)
    have h12_int : Integrable (fun ω ↦ finAvg (fun ξ₀ : ModeStep N ↦
        Z ω * Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω))) -
        Z ω * Real.exp (-measurePairing (v a) (X s₁ ω))) P := h1_int.sub h2_int
    have h3_int : Integrable (fun ω ↦ (δ : ℝ) * (Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
        ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)))) P := (hvQ_int a).const_mul (δ : ℝ)
    rw [← integral_const_mul, ← integral_sub h1_int h2_int, ← integral_sub h12_int h3_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Err]; rw [finAvg_const_mul]; ring
  rw [hcombine]
  refine (abs_finAvg_le _).trans ?_
  have hZ_pull : ∀ a, |∫ ω, Z ω * Err a ω ∂P| ≤ C_Z * ∫ ω, |Err a ω| ∂P := fun a ↦ by
    rw [← integral_const_mul]
    refine Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le ((hErr_int a).norm.const_mul C_Z)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hCZ ω) (abs_nonneg _)
  refine (finAvg_mono hZ_pull).trans ?_
  rw [finAvg_const_mul]
  have hsplit : ∀ a, ∫ ω, |Err a ω| ∂P = (∫ ω in E, |Err a ω| ∂P) + (∫ ω in Eᶜ, |Err a ω| ∂P) :=
    fun a ↦ (integral_add_compl hE (hErr_int a).norm).symm
  simp_rw [hsplit]
  rw [finAvg_add]
  have hE_part : finAvg (fun a ↦ ∫ ω in E, |Err a ω| ∂P) ≤
      (δ : ℝ) * dualPreciseConst N C_g A₄ K (δ : ℝ) := by
    have hv4_int : ∀ a, Integrable (fun ω ↦ measurePairing (fun x ↦ (v a x) ^ 4) (X s₁ ω))
        (P.restrict E) := fun a ↦ by
      obtain ⟨M, hM⟩ := (hv_bds.1 a).2.1
      exact (((hX.2.2.2.2.1 _ ((hv_bds.1 a).measurable.pow_const 4)
        ⟨M ^ 4, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 4⟩
        ).2 s₁).integrable one_le_two).restrict
    set cP : ℝ := (1 / 6 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) * C_g * Real.sqrt C_g *
        (δ : ℝ) * Real.sqrt (δ : ℝ) * K ^ 2 +
      ((δ : ℝ) ^ 2 / 4) * (1 + K / 2 + 2 * C_g * K + C_g * K ^ 2)
    have hcP_nn : 0 ≤ cP := by dsimp only [cP]; positivity
    have hle_a : ∀ a, ∫ ω in E, |Err a ω| ∂P ≤
        cP * ∫ ω in E, (K + measurePairing (fun x ↦ (v a x) ^ 4) (X s₁ ω)) ∂P := fun a ↦ by
      rw [← integral_const_mul]
      refine integral_mono_ae (hErr_int a).norm.restrict
        (((integrable_const K).add (hv4_int a)).const_mul cP) ?_
      filter_upwards [(ae_restrict_iff' hE).mpr hle_K] with ω hω
      have : IsFiniteMeasure (X s₁ ω) := hX.2.2.1 s₁ ω
      have hYs : (X s₁ ω).real Set.univ ≤ K := hω s₁ ⟨ha₀s₁, hs₁b⟩
      have hYs_nn : 0 ≤ (X s₁ ω).real Set.univ := ENNReal.toReal_nonneg
      have hprec := dualStep_exp_expansion_precise (fun i ↦ (hh_c2 i).continuous) hsum_sq hsmall
        (hw a).continuous (hw_nn a) (hw a).2.1 (X s₁ ω)
      have hV4_nn : 0 ≤ measurePairing (fun x ↦ (v a x) ^ 4) (X s₁ ω) :=
        measurePairing_nonneg fun _ ↦ by positivity
      have hfac1 : ((1 / 6 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) * C_g * Real.sqrt C_g *
            (δ : ℝ) * Real.sqrt (δ : ℝ) * ((X s₁ ω).real Set.univ) ^ 2 +
          ((δ : ℝ) ^ 2 / 4) *
            (1 + (X s₁ ω).real Set.univ / 2 + 2 * C_g * (X s₁ ω).real Set.univ +
              C_g * ((X s₁ ω).real Set.univ) ^ 2)) ≤ cP := by
        have hsq : ((X s₁ ω).real Set.univ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hYs_nn hYs 2
        dsimp only [cP]
        have ht1 : (1 / 6 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) * C_g * Real.sqrt C_g *
            (δ : ℝ) * Real.sqrt (δ : ℝ) * ((X s₁ ω).real Set.univ) ^ 2 ≤
            (1 / 6 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) * C_g * Real.sqrt C_g *
            (δ : ℝ) * Real.sqrt (δ : ℝ) * K ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have ht2 : ((δ : ℝ) ^ 2 / 4) * (1 + (X s₁ ω).real Set.univ / 2 +
            2 * C_g * (X s₁ ω).real Set.univ + C_g * ((X s₁ ω).real Set.univ) ^ 2) ≤
            ((δ : ℝ) ^ 2 / 4) * (1 + K / 2 + 2 * C_g * K + C_g * K ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        linarith
      exact hprec.trans (mul_le_mul hfac1 (add_le_add hYs le_rfl) (by positivity) hcP_nn)
    refine (finAvg_mono hle_a).trans ?_
    have hKv4_int : ∀ a, Integrable (fun ω ↦ K + measurePairing (fun x ↦ (v a x) ^ 4) (X s₁ ω))
        (P.restrict E) := fun a ↦ (integrable_const K).add (hv4_int a)
    rw [finAvg_const_mul, finAvg_integral hKv4_int]
    have havg_le : ∫ ω in E, finAvg (fun a ↦ K + measurePairing (fun x ↦ (v a x) ^ 4) (X s₁ ω))
        ∂P ≤ K * (1 + A₄) := by
      have hfin_int : Integrable (fun ω ↦
          finAvg (fun a ↦ K + measurePairing (fun x ↦ (v a x) ^ 4) (X s₁ ω))) (P.restrict E) := by
        simp only [finAvg_def]
        exact (integrable_finsetSum _ fun a _ ↦ hKv4_int a).div_const _
      refine (integral_mono_ae hfin_int (integrable_const (K * (1 + A₄))) ?_).trans ?_
      · filter_upwards [(ae_restrict_iff' hE).mpr hle_K] with ω hω
        have : IsFiniteMeasure (X s₁ ω) := hX.2.2.1 s₁ ω
        have hYs : (X s₁ ω).real Set.univ ≤ K := hω s₁ ⟨ha₀s₁, hs₁b⟩
        rw [finAvg_add, finAvg_const, finAvg_measurePairing
          (fun a ↦ (hv_bds.1 a).measurable.pow_const 4)
          (fun a ↦ by
            obtain ⟨M, hM⟩ := (hv_bds.1 a).2.1
            exact ⟨M ^ 4, fun x ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 4⟩)]
        have hmeas_avg : Measurable (fun x ↦ finAvg (fun a ↦ (v a x) ^ 4)) := by
          simp only [finAvg_def]
          exact (Finset.measurable_sum _ fun a _ ↦ (hv_bds.1 a).measurable.pow_const 4).div_const _
        have hpair : measurePairing (fun x ↦ finAvg (fun a ↦ (v a x) ^ 4)) (X s₁ ω) ≤
            A₄ * (X s₁ ω).real Set.univ :=
          (measurePairing_mono hmeas_avg
            ⟨A₄, fun x ↦ by
              rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact hv_bds.2.2.1 x⟩
            measurable_const ⟨A₄, fun _ ↦ by rw [abs_of_nonneg hA₄_nn]⟩ hv_bds.2.2.1).trans_eq
            (by rw [measurePairing_apply, integral_const, smul_eq_mul, mul_comm])
        nlinarith [mul_le_mul_of_nonneg_left hYs hA₄_nn]
      · rw [setIntegral_const, smul_eq_mul]
        have hPE : P.real E ≤ 1 := by
          rw [Measure.real_def, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := E))
        nlinarith [show 0 ≤ K * (1 + A₄) by positivity]
    refine (mul_le_mul_of_nonneg_left havg_le hcP_nn).trans_eq ?_
    dsimp only [cP, dualPreciseConst]; ring
  have hEc_part : finAvg (fun a ↦ ∫ ω in Eᶜ, |Err a ω| ∂P) ≤
      (δ : ℝ) * (A₂ * ∫ ω in Eᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) := by
    have hdom_a : ∀ a, Integrable (fun ω ↦ (δ : ℝ) * (1 + C_g * (X s₁ ω).real Set.univ) *
        measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω)) (P.restrict Eᶜ) := fun a ↦ by
      obtain ⟨M, hM⟩ := (hv_bds.1 a).2.1
      have hM_nn : 0 ≤ M := (abs_nonneg (v a 0)).trans (hM 0)
      have hY_L2 : MemLp (fun ω ↦ (X s₁ ω).real Set.univ) 2 (P.restrict Eᶜ) := by
        simpa [measurePairing_const_one] using
          ((hX.2.2.2.2.1 (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 s₁).restrict Eᶜ
      have hV2_am : AEStronglyMeasurable (fun ω ↦ measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω))
          (P.restrict Eᶜ) :=
        (hX.stronglyMeasurable_measurePairing ((hv_bds.1 a).measurable.pow_const 2)
          ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
          s₁).aestronglyMeasurable.restrict
      have hdom : Integrable (fun ω ↦ (δ : ℝ) * M ^ 2 *
          ((X s₁ ω).real Set.univ + C_g * ((X s₁ ω).real Set.univ) ^ 2)) (P.restrict Eᶜ) :=
        ((hY_L2.integrable one_le_two).add (hY_L2.integrable_sq.const_mul C_g)).const_mul _
      refine hdom.mono'
        ((aestronglyMeasurable_const.mul
          (aestronglyMeasurable_const.add (hY_L2.aestronglyMeasurable.const_mul C_g))).mul hV2_am)
        (ae_of_all _ fun ω ↦ ?_)
      have : IsFiniteMeasure (X s₁ ω) := hX.2.2.1 s₁ ω
      have hY_nn : 0 ≤ (X s₁ ω).real Set.univ := ENNReal.toReal_nonneg
      have hV2_nn : 0 ≤ measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω) :=
        measurePairing_nonneg fun _ ↦ sq_nonneg _
      have hV2_le : measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω) ≤
          M ^ 2 * (X s₁ ω).real Set.univ :=
        (le_abs_self _).trans (measurePairing_abs_le fun x ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hV2_le (by positivity)).trans_eq (by ring)
    have hle_a : ∀ a, ∫ ω in Eᶜ, |Err a ω| ∂P ≤
        ∫ ω in Eᶜ, ((δ : ℝ) * (1 + C_g * (X s₁ ω).real Set.univ) *
          measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω)) ∂P := fun a ↦
      integral_mono (hErr_int a).norm.restrict (hdom_a a) fun ω ↦ by
        have : IsFiniteMeasure (X s₁ ω) := hX.2.2.1 s₁ ω
        exact dualStep_exp_expansion_tail (fun i ↦ (hh_c2 i).continuous) hsum_sq hsmall
          (hw a).continuous (hw_nn a) (hw a).2.1 (X s₁ ω)
    refine (finAvg_mono hle_a).trans ?_
    rw [finAvg_integral hdom_a, ← mul_assoc, ← integral_const_mul]
    have hfin_int : Integrable (fun ω ↦ finAvg (fun a ↦
        (δ : ℝ) * (1 + C_g * (X s₁ ω).real Set.univ) *
          measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω))) (P.restrict Eᶜ) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum _ fun a _ ↦ hdom_a a).div_const _
    refine integral_mono_ae hfin_int (hS_int.restrict.const_mul ((δ : ℝ) * A₂)) ?_
    filter_upwards [ae_restrict_of_ae hle_S] with ω hω
    have : IsFiniteMeasure (X s₁ ω) := hX.2.2.1 s₁ ω
    have hYs : (X s₁ ω).real Set.univ ≤ S ω := hω s₁ ⟨ha₀s₁, hs₁b⟩
    have hYs_nn : 0 ≤ (X s₁ ω).real Set.univ := ENNReal.toReal_nonneg
    rw [finAvg_const_mul, finAvg_measurePairing (fun a ↦ (hv_bds.1 a).measurable.pow_const 2)
      (fun a ↦ by
        obtain ⟨M, hM⟩ := (hv_bds.1 a).2.1
        exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)]
    have hmeas_avg : Measurable (fun x ↦ finAvg (fun a ↦ (v a x) ^ 2)) := by
      simp only [finAvg_def]
      exact (Finset.measurable_sum _ fun a _ ↦ (hv_bds.1 a).measurable.pow_const 2).div_const _
    have hpair : measurePairing (fun x ↦ finAvg (fun a ↦ (v a x) ^ 2)) (X s₁ ω) ≤
        A₂ * (X s₁ ω).real Set.univ :=
      (measurePairing_mono hmeas_avg
        ⟨A₂, fun x ↦ by
          rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hv_bds.2.1 x⟩
        measurable_const ⟨A₂, fun _ ↦ by rw [abs_of_nonneg hA₂_nn]⟩ hv_bds.2.1).trans_eq
        (by rw [measurePairing_apply, integral_const, smul_eq_mul, mul_comm])
    have h1 : (δ : ℝ) * (1 + C_g * (X s₁ ω).real Set.univ) *
        measurePairing (fun x ↦ finAvg (fun a ↦ (v a x) ^ 2)) (X s₁ ω) ≤
        (δ : ℝ) * A₂ * ((X s₁ ω).real Set.univ + C_g * ((X s₁ ω).real Set.univ) ^ 2) :=
      (mul_le_mul_of_nonneg_left hpair (by positivity)).trans_eq (by ring)
    have hsq : ((X s₁ ω).real Set.univ) ^ 2 ≤ (S ω) ^ 2 := pow_le_pow_left₀ hYs_nn hYs 2
    exact h1.trans (mul_le_mul_of_nonneg_left
      (add_le_add hYs (mul_le_mul_of_nonneg_left hsq hCg_nn)) (by positivity))
  exact (mul_le_mul_of_nonneg_left (add_le_add hE_part hEc_part) hCZ_nn).trans_eq (by ring)

private lemma trotter_one_step_diff_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g B₁ B₂ : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁) (hB₂ : ∀ i x, |Δ (h i) x| ≤ B₂)
    {α : Type*} [Fintype α] [Nonempty α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    (hw_nn : ∀ a x, 0 ≤ w a x)
    {A₂ A₄ G₄ L₂ : ℝ}
    (hA₂ : ∀ x, finAvg (fun a ↦ (w a x) ^ 2) ≤ A₂)
    (hA₄ : ∀ x, finAvg (fun a ↦ (w a x) ^ 4) ≤ A₄)
    (hG₄ : ∀ x, finAvg (fun a ↦ ‖fderiv ℝ (w a) x‖ ^ 4) ≤ G₄)
    (hL₂ : ∀ x, finAvg (fun a ↦ (Δ (w a) x) ^ 2) ≤ L₂)
    {a₀ s₁ s₂ b : ℝ≥0} (ha₀s₁ : a₀ ≤ s₁) (hs₁s₂ : s₁ ≤ s₂) (hs₂b : s₂ ≤ b)
    (hsmall : ((N + 1 : ℕ) : ℝ) * ((s₂ - s₁ : ℝ≥0) : ℝ) * C_g ≤ 1 / 4)
    {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable[ℱ a₀] Z)
    {C_Z : ℝ} (hCZ_nn : 0 ≤ C_Z) (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    {S : Ω → ℝ} {E : Set Ω} (hE : MeasurableSet E)
    (hS_int : Integrable (fun ω ↦ S ω + C_g * (S ω) ^ 2) P)
    (hle_S : ∀ᵐ ω ∂P, ∀ r ∈ Icc a₀ b, (X r ω).real Set.univ ≤ S ω)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hle_K : ∀ᵐ ω ∂P, ω ∈ E → ∀ r ∈ Icc a₀ b, (X r ω).real Set.univ ≤ K) :
    let δ : ℝ≥0 := s₂ - s₁
    let E₂ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
    let Y₀ := μ.real Set.univ
    |finAvg (fun a ↦ ∫ ω, Z ω * Real.exp (-measurePairing (w a) (X s₂ ω)) ∂P) -
      finAvg (fun a ↦ finAvg (fun ξ₀ : ModeStep N ↦
        ∫ ω, Z ω * Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω)) ∂P))| ≤
      (1 / 2 : ℝ) * C_Z * A₂ * covApproxErr g h X P s₁ s₂ +
      (δ : ℝ) * ((1 / 2 : ℝ) * C_Z * freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K (δ : ℝ) +
        C_Z * dualPreciseConst N C_g A₄ K (δ : ℝ)) +
      2 * C_Z * A₂ * (δ : ℝ) * ∫ ω in Eᶜ, (S ω + C_g * (S ω) ^ 2) ∂P := by
  dsimp only
  set δ : ℝ≥0 := s₂ - s₁
  set vr : α → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ := fun a r ↦ heatSemigroupApply (s₂ - r) (w a)
  set v : α → EuclideanSpace ℝ (Fin d) → ℝ := fun a ↦ heatSemigroupApply δ (w a)
  have hZ_s₁ : StronglyMeasurable[ℱ s₁] Z := hZ_meas.mono (ℱ.mono ha₀s₁)
  have hZ_sm : StronglyMeasurable Z := hZ_meas.mono (ℱ.le a₀)
  have hδ_coe : (δ : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := NNReal.coe_sub hs₁s₂
  set I₁ := finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Z ω *
    Real.exp (-measurePairing (vr a r) (X r ω)) *
    ((1 / 2 : ℝ) * (measurePairing (fun x ↦ (vr a r x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * vr a r x * vr a r y ∂(X r ω)) ∂(X r ω))) ∂P) ∂nnvolume)
  set I₂ := finAvg (fun a ↦ ∫ r in Ioc s₁ s₂, (∫ ω, Z ω *
    Real.exp (-measurePairing (vr a r) (X r ω)) *
    ((1 / 2 : ℝ) * modeQuadForm h (vr a r) (X r ω)) ∂P) ∂nnvolume)
  set I₃ := finAvg (fun a ↦ (δ : ℝ) * ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) *
    ((1 / 2 : ℝ) * modeQuadForm h (v a) (X s₁ ω)) ∂P)
  set J₀ := finAvg (fun a ↦ ∫ ω, Z ω * Real.exp (-measurePairing (v a) (X s₁ ω)) ∂P)
  set F_top := finAvg (fun a ↦ ∫ ω, Z ω * Real.exp (-measurePairing (w a) (X s₂ ω)) ∂P)
  set F_bot := finAvg (fun a ↦ finAvg (fun ξ₀ : ModeStep N ↦
    ∫ ω, Z ω * Real.exp (-measurePairing (dualStep N h δ ξ₀ (w a)) (X s₁ ω)) ∂P))
  have hito : F_top - J₀ = I₁ := by
    rw [← finAvg_sub]
    congr 1; ext a
    obtain ⟨M, hM⟩ := (hw a).2.1
    exact hX.integral_mul_exp_neg_heatFlow_sub hg (hw a).continuous (hw_nn a) hM hs₁s₂ hZ_s₁ hCZ
  have hdecomp : F_top - F_bot = (I₁ - I₂) + (I₂ - I₃) - (F_bot - J₀ - I₃) := by linarith
  change |F_top - F_bot| ≤ _
  rw [hdecomp]
  have hp1 := trotter_piece1_cov_le hX hg hCg_nn hCg hh_c2 hsum_sq hw hw_nn hA₂ (s₁ := s₁)
    (s₂ := s₂) hZ_sm hCZ_nn hCZ
  have hp2 := trotter_piece2_freeze_le hX hg hCg_nn hCg hh_c2 hsum_sq hB₁ hB₂ hw hw_nn hA₂ hA₄
    hG₄ hL₂ ha₀s₁ hs₁s₂ hs₂b hZ_sm hCZ_nn hCZ hE hS_int hle_S hK_nn hle_K
  have hp3 := trotter_piece3_dual_le hX hCg_nn hh_c2 hsum_sq hsmall hw hw_nn hA₂ hA₄ hG₄ hL₂
    ha₀s₁ (hs₁s₂.trans hs₂b) hZ_sm hCZ_nn hCZ hE hS_int hle_S hK_nn hle_K
  have htri1 := abs_sub ((I₁ - I₂) + (I₂ - I₃)) (F_bot - J₀ - I₃)
  have htri2 := abs_add_le (I₁ - I₂) (I₂ - I₃)
  rw [← hδ_coe] at hp2
  linarith

private lemma abs_sub_fin_telescope (F : ℕ → ℝ) (m : ℕ) :
    |F m - F 0| ≤ ∑ j : Fin m, |F (j.1 + 1) - F j.1| := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsplit : F (k + 1) - F 0 = (F k - F 0) + (F (k + 1) - F k) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add ih le_rfl)

private lemma tendsto_freezeSliceConst_zero (N : ℕ) (C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K : ℝ)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ K (u n)) atTop (𝓝 0) := by
  dsimp only [freezeSliceConst]
  have hsq : Tendsto (fun n ↦ (u n) ^ 2) atTop (𝓝 0) := by simpa using hu.pow 2
  have h1 : Tendsto (fun n ↦ (1 + C_g * K) * Real.sqrt (K ^ 2 * A₄) *
      Real.sqrt (2 * K ^ 2 * L₂ * (u n) ^ 2 +
        4 * A₂ * (Y₀ + C_g * E₂) * u n + 4 * L₂ * E₂ * (u n) ^ 2)) atTop (𝓝 0) := by
    have hin : Tendsto (fun n ↦ 2 * K ^ 2 * L₂ * (u n) ^ 2 +
        4 * A₂ * (Y₀ + C_g * E₂) * u n + 4 * L₂ * E₂ * (u n) ^ 2) atTop (𝓝 0) := by
      simpa using ((hsq.const_mul _).add (hu.const_mul _)).add (hsq.const_mul _)
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hin).const_mul _
  have h2 : Tendsto (fun n ↦ 2 * K * (1 + C_g * K) * Real.sqrt (L₂ * A₂) * u n) atTop (𝓝 0) := by
    simpa using hu.const_mul _
  have h3 : Tendsto (fun n ↦ Real.sqrt (A₄ * (Y₀ + C_g * E₂) * u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hu.const_mul (A₄ * (Y₀ + C_g * E₂)))
  have h4 : Tendsto (fun n ↦ (A₂ + L₂ + 1 + G₄) * Y₀ * u n) atTop (𝓝 0) := by
    simpa using hu.const_mul _
  have h5 : Tendsto (fun n ↦ ((N + 1 : ℕ) : ℝ) * Real.sqrt (4 * C_g * K ^ 2 * A₂) *
      Real.sqrt (2 * (C_g * A₂) * (Y₀ + C_g * E₂) * u n +
        2 * (3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂) * E₂ * (u n) ^ 2))
      atTop (𝓝 0) := by
    have hin : Tendsto (fun n ↦ 2 * (C_g * A₂) * (Y₀ + C_g * E₂) * u n +
        2 * (3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂) * E₂ * (u n) ^ 2)
        atTop (𝓝 0) := by
      simpa using (hu.const_mul _).add (hsq.const_mul _)
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hin).const_mul _
  simpa using (((h1.add h2).add h3).add h4).add h5

private lemma tendsto_dualPreciseConst_zero (N : ℕ) (C_g A₄ K : ℝ)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ dualPreciseConst N C_g A₄ K (u n)) atTop (𝓝 0) := by
  dsimp only [dualPreciseConst]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (u n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hu
  have h1 : Tendsto (fun n ↦ (1 / 6 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) * C_g * Real.sqrt C_g *
      Real.sqrt (u n) * K ^ 2) atTop (𝓝 0) := by
    simpa using (hsqrt.const_mul _).mul_const _
  have h2 : Tendsto (fun n ↦ (u n / 4) * (1 + K / 2 + 2 * C_g * K + C_g * K ^ 2))
      atTop (𝓝 0) := by
    simpa using (hu.div_const 4).mul_const _
  simpa using (h1.add h2).mul_const _

/-- **Single-solution Trotter duality approximation**: for any solution `X`, smooth finite-rank
modes `h`, bounded `C²` nonnegative test function `u`, `a < b`, bounded `ℱ_a`-measurable weight
`Z`, and `ε > 0`, the `(n + 1)`-step Trotter dual approximates `E[Z exp(-⟨u, X_b⟩)]` within
`(1/2) C_Z A₂ covApproxErr g h X P a b + ε` for all sufficiently large `n`. -/
theorem IsSuperprocessMartingaleSolution.eventually_abs_sub_trotterDual_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    {a b : ℝ≥0} (hab : a < b)
    {Z : Ω → ℝ} (hZ_meas : StronglyMeasurable[ℱ a] Z)
    {C_Z : ℝ} (hCZ : ∀ ω, |Z ω| ≤ C_Z)
    {ε : ℝ} (hε : 0 < ε) :
    let δ : ℕ → ℝ≥0 := fun n ↦ ⟨((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 1), by
      have : (a : ℝ) < (b : ℝ) := hab; positivity⟩
    ∀ᶠ n : ℕ in atTop,
      |∫ ω, Z ω * Real.exp (-measurePairing u (X b ω)) ∂P -
        finAvg (fun ξ : Fin (n + 1) → ModeStep N ↦
          ∫ ω, Z ω *
            Real.exp (-measurePairing (dualIterate N h (δ n) u (n + 1) ξ) (X a ω)) ∂P)| ≤
        (1 / 2 : ℝ) * C_Z * (M ^ 2 * Real.exp (C_g * ((b : ℝ) - (a : ℝ)))) *
          covApproxErr g h X P a b + ε := by
  dsimp only
  have : IsProbabilityMeasure P := hX.1
  have hCZ_nn : 0 ≤ C_Z := by
    by_cases hΩ : Nonempty Ω
    · exact (abs_nonneg (Z hΩ.some)).trans (hCZ hΩ.some)
    · exfalso
      have h0 : P Set.univ = 0 := by
        rw [show (Set.univ : Set Ω) = ∅ from eq_empty_of_forall_notMem fun ω _ ↦ hΩ ⟨ω⟩,
          measure_empty]
      exact one_ne_zero (measure_univ.symm.trans h0)
  set T : ℝ := (b : ℝ) - (a : ℝ)
  have hT_pos : 0 < T := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  set δ : ℕ → ℝ≥0 := fun n ↦ ⟨T / ((n : ℝ) + 1), by positivity⟩
  have hδ_coe : ∀ n, (δ n : ℝ) = T / ((n : ℝ) + 1) := fun _ ↦ rfl
  have hδ_lim : Tendsto (fun n : ℕ ↦ (δ n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_le_T : ∀ n, (δ n : ℝ) ≤ T := fun n ↦ by
    rw [hδ_coe]
    exact div_le_self hT_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose b₁ hb₁ using fun i ↦ (hh_c2 i).2.2.1
  choose b₂ hb₂ using fun i ↦ (hh_c2 i).2.2.2
  set B₁ : ℝ := ∑ i : Fin (N + 1), max (b₁ i) 0
  set B₂ : ℝ := ∑ i : Fin (N + 1), max (b₂ i) 0
  have hB₁_nn : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁ := fun i x ↦
    ((hb₁ i x).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (b₁ j) 0) (Finset.mem_univ i))
  have hB₂ : ∀ i x, |Δ (h i) x| ≤ B₂ := fun i x ↦
    ((hb₂ i x).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (b₂ j) 0) (Finset.mem_univ i))
  obtain ⟨M₁, hM₁⟩ := hu.2.2.1
  obtain ⟨M₂, hM₂⟩ := hu.2.2.2
  set A₂ : ℝ := M ^ 2 * Real.exp (C_g * T)
  set A₄ : ℝ := M ^ 4 * Real.exp (7 * C_g * T)
  set G₄ : ℝ := (M₁ ^ 4 + (6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2 +
      8 * ((N + 1 : ℕ) : ℝ) ^ 2 * B₁ ^ 4 * T) * A₄) *
    Real.exp (((20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) + 1) * T)
  set L₂ : ℝ := (M₂ ^ 2 + ((1 + T) + 3 * C_g * T * (1 + T) +
      12 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2 + 3 * ((N + 1 : ℕ) : ℝ) * B₂ ^ 2) *
      (G₄ + A₂ + 1)) *
    Real.exp (((1 + 3 * C_g * (1 + T)) + 1) * T)
  set E₂ : ℝ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
  set Y₀ : ℝ := μ.real Set.univ
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  obtain ⟨hE_meas, hS_int, hle_S, hle_K, htend_tail⟩ :=
    hX.dyadicSup_totalMass_props hCg_nn hab
  set Yp : ℝ≥0 → Ω → ℝ := fun r ω ↦ (X r ω).real Set.univ
  set S : Ω → ℝ := fun ω ↦ (dyadicSup a b Yp b ω).toReal
  set E : ℕ → Set Ω := fun K ↦ {ω | dyadicSup a b Yp b ω ≤ ENNReal.ofReal (K : ℝ)}
  have htail_lim : Tendsto (fun K : ℕ ↦
      2 * C_Z * A₂ * T * ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) atTop (𝓝 0) := by
    simpa using htend_tail.const_mul (2 * C_Z * A₂ * T)
  obtain ⟨K, hK_tail⟩ : ∃ K : ℕ,
      2 * C_Z * A₂ * T * ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P < ε / 2 :=
    (htail_lim.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hsmall_ev : ∀ᶠ n : ℕ in atTop, ((N + 1 : ℕ) : ℝ) * (δ n : ℝ) * C_g ≤ 1 / 4 := by
    have hlim : Tendsto (fun n : ℕ ↦ ((N + 1 : ℕ) : ℝ) * (δ n : ℝ) * C_g) atTop (𝓝 0) := by
      simpa using (hδ_lim.const_mul ((N + 1 : ℕ) : ℝ)).mul_const C_g
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hrem_lim : Tendsto (fun n : ℕ ↦
      T * ((1 / 2 : ℝ) * C_Z * freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ (K : ℝ) (δ n : ℝ) +
        C_Z * dualPreciseConst N C_g A₄ (K : ℝ) (δ n : ℝ))) atTop (𝓝 0) := by
    have hf := (tendsto_freezeSliceConst_zero N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ (K : ℝ) hδ_lim
      ).const_mul ((1 / 2 : ℝ) * C_Z)
    have hd := (tendsto_dualPreciseConst_zero N C_g A₄ (K : ℝ) hδ_lim).const_mul C_Z
    simpa using (hf.add hd).const_mul T
  have hrem_ev : ∀ᶠ n : ℕ in atTop,
      T * ((1 / 2 : ℝ) * C_Z * freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ (K : ℝ) (δ n : ℝ) +
        C_Z * dualPreciseConst N C_g A₄ (K : ℝ) (δ n : ℝ)) ≤ ε / 2 :=
    (hrem_lim.eventually (Iio_mem_nhds (half_pos hε))).mono fun _ h ↦ h.le
  filter_upwards [hsmall_ev, hrem_ev] with n hsmall hrem
  let t : ℕ → ℝ≥0 := fun j ↦ a + (j : ℝ≥0) * δ n
  have ht_mono : Monotone t := fun j₁ j₂ hj ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) bot_le)
  have ht_zero : t 0 = a := by simp [t]
  have ht_last : t (n + 1) = b := by
    apply NNReal.eq
    simp only [t, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hδ_coe]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [mul_div_cancel₀ T hpos]
    dsimp only [T]; ring
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = δ n := fun j ↦ by
    apply NNReal.eq
    rw [NNReal.coe_sub (ht_mono (Nat.le_succ j))]
    simp only [t, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]
    push_cast; ring
  let F : ℕ → ℝ := fun j ↦ finAvg (fun ξ : Fin (n + 1 - j) → ModeStep N ↦
    ∫ ω, Z ω * Real.exp (-measurePairing (dualIterate N h (δ n) u (n + 1 - j) ξ) (X (t j) ω)) ∂P)
  have hF_last : F (n + 1) = ∫ ω, Z ω * Real.exp (-measurePairing u (X b ω)) ∂P := by
    dsimp only [F]
    rw [Nat.sub_self, ht_last]
    simp [dualIterate_zero, finAvg_const]
  have hF_zero : F 0 = finAvg (fun ξ : Fin (n + 1) → ModeStep N ↦
      ∫ ω, Z ω *
        Real.exp (-measurePairing (dualIterate N h (δ n) u (n + 1) ξ) (X a ω)) ∂P) := by
    dsimp only [F]; rw [Nat.sub_zero, ht_zero]
  rw [← hF_last, ← hF_zero]
  refine (abs_sub_fin_telescope F (n + 1)).trans ?_
  have hstep_j : ∀ j : Fin (n + 1),
      |F (j.1 + 1) - F j.1| ≤
        (1 / 2 : ℝ) * C_Z * A₂ * covApproxErr g h X P (t j.1) (t (j.1 + 1)) +
        (δ n : ℝ) * ((1 / 2 : ℝ) * C_Z *
          freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ (K : ℝ) (δ n : ℝ) +
          C_Z * dualPreciseConst N C_g A₄ (K : ℝ) (δ n : ℝ)) +
        2 * C_Z * A₂ * (δ n : ℝ) * ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P := fun j ↦ by
    set k : ℕ := n + 1 - (j.1 + 1)
    have hkj : n + 1 - j.1 = k + 1 := by omega
    have hkT : (k : ℝ) * (δ n : ℝ) ≤ T := by
      have hk_le : (k : ℝ) ≤ ((n : ℝ) + 1) := by
        have : k ≤ n + 1 := by omega
        exact_mod_cast this
      rw [hδ_coe]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc (k : ℝ) * (T / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 1) * (T / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = T := mul_div_cancel₀ T hpos.ne'
    let w : (Fin k → ModeStep N) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun ξ' ↦ dualIterate N h (δ n) u k ξ'
    have hreg := dualIterate_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall hu hu_nn k
    have hw_A₂ : ∀ x, finAvg (fun ξ' ↦ (w ξ' x) ^ 2) ≤ A₂ := fun x ↦ by
      have hexp : C_g * (k : ℝ) * (δ n : ℝ) ≤ C_g * T := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkT hCg_nn
      exact (finAvg_dualIterate_sq_le hh_c2 hsum_sq hsmall hu hu_nn hM k x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (sq_nonneg M))
    have hw_A₄ : ∀ x, finAvg (fun ξ' ↦ (w ξ' x) ^ 4) ≤ A₄ := fun x ↦ by
      have hexp : 7 * C_g * (k : ℝ) * (δ n : ℝ) ≤ 7 * C_g * T := by
        have h1 : 7 * C_g * (k : ℝ) * (δ n : ℝ) = (7 * C_g) * ((k : ℝ) * (δ n : ℝ)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hkT (by positivity)
      exact (finAvg_dualIterate_pow4_le hh_c2 hsum_sq hsmall hu hu_nn hM k x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
    have hw_G₄ : ∀ x, finAvg (fun ξ' ↦ ‖fderiv ℝ (w ξ') x‖ ^ 4) ≤ G₄ := fun x ↦ by
      have hexp : ((20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) + 1) * (k : ℝ) * (δ n : ℝ) ≤
          ((20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) + 1) * T := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkT (by positivity)
      exact (finAvg_norm_fderiv_dualIterate_pow4_le hh_c2 hsum_sq hB₁_nn hB₁ hsmall (hδ_le_T n)
        hu hu_nn hM hM₁ k hkT x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
    have hw_L₂ : ∀ x, finAvg (fun ξ' ↦ (Δ (w ξ') x) ^ 2) ≤ L₂ := fun x ↦ by
      have hexp : ((1 + 3 * C_g * (1 + T)) + 1) * (k : ℝ) * (δ n : ℝ) ≤
          ((1 + 3 * C_g * (1 + T)) + 1) * T := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hkT (by positivity)
      exact (finAvg_sq_laplacian_dualIterate_le hh_c2 hsum_sq hB₁_nn hB₁ hB₂ hsmall (hδ_le_T n)
        hu hu_nn hM hM₁ hM₂ k hkT x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
    have hF_bot_eq : F j.1 = finAvg (fun ξ' : Fin k → ModeStep N ↦
        finAvg (fun ξ₀ : ModeStep N ↦
          ∫ ω, Z ω * Real.exp (-measurePairing (dualStep N h (δ n) ξ₀ (w ξ'))
            (X (t j.1) ω)) ∂P)) := by
      dsimp only [F]
      have hcast : ∀ m (hm : m = k + 1),
          finAvg (fun ξ : Fin m → ModeStep N ↦
            ∫ ω, Z ω * Real.exp (-measurePairing (dualIterate N h (δ n) u m ξ)
              (X (t j.1) ω)) ∂P) =
          finAvg (fun ξ : Fin (k + 1) → ModeStep N ↦
            ∫ ω, Z ω * Real.exp (-measurePairing (dualIterate N h (δ n) u (k + 1) ξ)
              (X (t j.1) ω)) ∂P) := by rintro _ rfl; rfl
      rw [hcast (n + 1 - j.1) hkj, finAvg_fin_succ]
      have hrew : ∀ (ξ₀ : ModeStep N) (ξ' : Fin k → ModeStep N),
          dualIterate N h (δ n) u (k + 1) (Fin.cons ξ₀ ξ') =
            dualStep N h (δ n) ξ₀ (w ξ') := fun ξ₀ ξ' ↦ by
        simp [dualIterate_succ, w]
      simp_rw [hrew]
      exact finAvg_comm _
    rw [hF_bot_eq]
    have ha_tj : a ≤ t j.1 := ht_zero ▸ ht_mono (Nat.zero_le _)
    have ht_step_le : t j.1 ≤ t (j.1 + 1) := ht_mono (Nat.le_succ _)
    have ht_b : t (j.1 + 1) ≤ b := ht_last ▸ ht_mono (Nat.succ_le_of_lt j.2)
    have hstep := trotter_one_step_diff_le hX hg hCg_nn hCg hh_c2 hsum_sq hB₁ hB₂
      (fun ξ' ↦ (hreg ξ').2) (fun ξ' ↦ (hreg ξ').1) hw_A₂ hw_A₄ hw_G₄ hw_L₂
      ha_tj ht_step_le ht_b (by rw [ht_step j.1]; exact hsmall) hZ_meas hCZ_nn hCZ
      (hE_meas K) hS_int hle_S (Nat.cast_nonneg K) (hle_K K)
    rw [ht_step j.1] at hstep
    exact hstep
  refine (Finset.sum_le_sum fun j _ ↦ hstep_j j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hX.covApproxErr_sum_partition hg (fun i ↦ (hh_c2 i).continuous) (fun i ↦ (hh_c2 i).2.1)
      ht_mono (n + 1),
    ht_zero, ht_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnδ : ((n + 1 : ℕ) : ℝ) * (δ n : ℝ) = T := by
    rw [hδ_coe]; push_cast
    exact mul_div_cancel₀ T (by positivity)
  have hterm2 : ((n + 1 : ℕ) : ℝ) * ((δ n : ℝ) * ((1 / 2 : ℝ) * C_Z *
      freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ (K : ℝ) (δ n : ℝ) +
      C_Z * dualPreciseConst N C_g A₄ (K : ℝ) (δ n : ℝ))) =
      T * ((1 / 2 : ℝ) * C_Z *
        freezeSliceConst N C_g B₁ B₂ A₂ A₄ G₄ L₂ Y₀ E₂ (K : ℝ) (δ n : ℝ) +
        C_Z * dualPreciseConst N C_g A₄ (K : ℝ) (δ n : ℝ)) := by
    rw [← mul_assoc, hnδ]
  have hterm3 : ((n + 1 : ℕ) : ℝ) * (2 * C_Z * A₂ * (δ n : ℝ) *
      ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) =
      2 * C_Z * A₂ * T * ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P := by
    calc ((n + 1 : ℕ) : ℝ) * (2 * C_Z * A₂ * (δ n : ℝ) *
          ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P)
        = 2 * C_Z * A₂ * (((n + 1 : ℕ) : ℝ) * (δ n : ℝ)) *
          ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P := by ring
      _ = 2 * C_Z * A₂ * T * ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P := by rw [hnδ]
  rw [hterm2, hterm3]
  linarith

/-- **Two-solution Trotter duality comparison** across arbitrary sample-space universes `Type u`
and `Type v`: if two martingale-problem solutions `X₁`, `X₂` have equal weighted exponential
Laplace functionals at time `a` against all bounded `C²` nonnegative test functions, then their
difference at any `b > a` is controlled purely by the finite-rank covariance approximation errors
`covApproxErr g h X₁ P₁ a b + covApproxErr g h X₂ P₂ a b`. -/
theorem abs_integral_mul_exp_neg_sub_le_covApproxErr.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂)
    (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    {a b : ℝ≥0} (hab : a < b)
    {Z₁ : Ω₁ → ℝ} {Z₂ : Ω₂ → ℝ}
    (hZ₁ : StronglyMeasurable[ℱ₁ a] Z₁) (hZ₂ : StronglyMeasurable[ℱ₂ a] Z₂)
    {C_Z : ℝ} (hCZ₁ : ∀ ω, |Z₁ ω| ≤ C_Z) (hCZ₂ : ∀ ω, |Z₂ ω| ≤ C_Z)
    (heq_a : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, IsBoundedC2 w → (∀ x, 0 ≤ w x) →
      ∫ ω, Z₁ ω * Real.exp (-measurePairing w (X₁ a ω)) ∂P₁ =
        ∫ ω, Z₂ ω * Real.exp (-measurePairing w (X₂ a ω)) ∂P₂) :
    |∫ ω, Z₁ ω * Real.exp (-measurePairing u (X₁ b ω)) ∂P₁ -
      ∫ ω, Z₂ ω * Real.exp (-measurePairing u (X₂ b ω)) ∂P₂| ≤
      (1 / 2 : ℝ) * C_Z * (M ^ 2 * Real.exp (C_g * ((b : ℝ) - (a : ℝ)))) *
        (covApproxErr g h X₁ P₁ a b + covApproxErr g h X₂ P₂ a b) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℕ → ℝ≥0 := fun n ↦ ⟨((b : ℝ) - (a : ℝ)) / ((n : ℝ) + 1), by
    have : (a : ℝ) < (b : ℝ) := hab; positivity⟩
  have h1 := hX₁.eventually_abs_sub_trotterDual_le hg hCg_nn hCg hh_c2 hsum_sq hu hu_nn hM hab
    hZ₁ hCZ₁ (half_pos hε)
  have h2 := hX₂.eventually_abs_sub_trotterDual_le hg hCg_nn hCg hh_c2 hsum_sq hu hu_nn hM hab
    hZ₂ hCZ₂ (half_pos hε)
  have hsmall_ev : ∀ᶠ n : ℕ in atTop, ((N + 1 : ℕ) : ℝ) * (δ n : ℝ) * C_g ≤ 1 / 4 := by
    have hδ_lim : Tendsto (fun n : ℕ ↦ (δ n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun n : ℕ ↦ ((N + 1 : ℕ) : ℝ) * (δ n : ℝ) * C_g) atTop (𝓝 0) := by
      simpa using (hδ_lim.const_mul ((N + 1 : ℕ) : ℝ)).mul_const C_g
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  obtain ⟨n, hn1, hn2, hsmall⟩ := (h1.and (h2.and hsmall_ev)).exists
  set D₁ := finAvg (fun ξ : Fin (n + 1) → ModeStep N ↦
    ∫ ω, Z₁ ω * Real.exp (-measurePairing (dualIterate N h (δ n) u (n + 1) ξ) (X₁ a ω)) ∂P₁)
  set D₂ := finAvg (fun ξ : Fin (n + 1) → ModeStep N ↦
    ∫ ω, Z₂ ω * Real.exp (-measurePairing (dualIterate N h (δ n) u (n + 1) ξ) (X₂ a ω)) ∂P₂)
  have hdual_eq : D₁ = D₂ := by
    dsimp only [D₁, D₂]; congr 1; ext ξ
    have hreg := dualIterate_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall hu hu_nn (n + 1) ξ
    exact heq_a _ hreg.2 hreg.1
  have htri := abs_sub_le (∫ ω, Z₁ ω * Real.exp (-measurePairing u (X₁ b ω)) ∂P₁) D₁
    (∫ ω, Z₂ ω * Real.exp (-measurePairing u (X₂ b ω)) ∂P₂)
  rw [hdual_eq] at hn1
  rw [hdual_eq, abs_sub_comm D₂] at htri
  linarith

end TrotterDualityComparison

end ProbabilityTheory
