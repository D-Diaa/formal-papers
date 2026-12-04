module

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sequential Stochastic Little-o and Hilbert-Space Empirical Mean Rates

Develops sequential stochastic convergence rates (`ProbabilityTheory.IsLittleOInProbability`),
their algebraic calculus and interplay with `ProbabilityTheory.IsBigOInProbability`, and the
finite-sample `L²` variance bound and `O_P(n_k^{-1/2})` rate for independent empirical means in
separable real Hilbert spaces.

## Main declarations

- `ProbabilityTheory.IsLittleOInProbability`, `ProbabilityTheory.isLittleOInProbability_def`,
  `ProbabilityTheory.isLittleOInProbability_iff`,
  `ProbabilityTheory.isLittleOInProbability_iff_abs`,
  `ProbabilityTheory.isLittleOInProbability_one_iff`: sequential `o_P(r)` definition and
  characterizations.
- `ProbabilityTheory.IsLittleOInProbability.neg`, `ProbabilityTheory.IsLittleOInProbability.mono`,
  `ProbabilityTheory.IsLittleOInProbability.add`, `ProbabilityTheory.IsLittleOInProbability.sub`,
  `ProbabilityTheory.IsLittleOInProbability.smul`,
  `ProbabilityTheory.IsBigOInProbability.mul_isLittleOInProbability`,
  `ProbabilityTheory.IsLittleOInProbability.mul_isBigOInProbability`,
  `ProbabilityTheory.IsLittleOInProbability.mul`,
  `ProbabilityTheory.IsBigOInProbability.isLittleOInProbability_of_tendsto_zero`,
  `ProbabilityTheory.IsBigOInProbability.isLittleOInProbability_one_of_tendsto_zero`,
  `ProbabilityTheory.IsLittleOInProbability.isBigOInProbability`: sequential `o_P` calculus and
  bridges with `IsBigOInProbability`.
- `ProbabilityTheory.integral_norm_smul_sum_sub_sq_le`,
  `ProbabilityTheory.isBigOInProbability_norm_empiricalMean_sub`: Hilbert-space independent
  empirical-mean `L²` variance bound and `O_P(n_k^{-1/2})` rate.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Stochastic Little-o (`IsLittleOInProbability`) and `O_P` / `o_P` Algebra -/

section LittleOInProbability

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- Sequential stochastic negligibility `X = o_P(r)` as `k → ∞`. -/
def IsLittleOInProbability (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun k ↦ (μ k).real {ω | ε * |r k| < |X k ω|}) atTop (𝓝 0)

/-- Definitional expansion of `IsLittleOInProbability`. -/
theorem isLittleOInProbability_def (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (r : ℕ → ℝ) :
    IsLittleOInProbability μ X r =
      (∀ ε > 0, Tendsto (fun k ↦ (μ k).real {ω | ε * |r k| < |X k ω|}) atTop (𝓝 0)) := by rfl

/-- Biconditional unfolding of `IsLittleOInProbability`. -/
theorem isLittleOInProbability_iff (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (r : ℕ → ℝ) :
    IsLittleOInProbability μ X r ↔
      ∀ ε > 0, Tendsto (fun k ↦ (μ k).real {ω | ε * |r k| < |X k ω|}) atTop (𝓝 0) := Iff.rfl

/-- `IsLittleOInProbability` depends only on the absolute values `|X k|` and `|r k|`. -/
@[simp]
theorem isLittleOInProbability_iff_abs (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (r : ℕ → ℝ) :
    IsLittleOInProbability μ (fun k ω ↦ |X k ω|) (fun k ↦ |r k|) ↔
      IsLittleOInProbability μ X r := by simp [IsLittleOInProbability]

/-- Characterization of `o_P(1)` (convergence to zero in probability). -/
theorem isLittleOInProbability_one_iff (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) :
    IsLittleOInProbability μ X (fun _ ↦ 1) ↔
      ∀ ε > 0, Tendsto (fun k ↦ (μ k).real {ω | ε < |X k ω|}) atTop (𝓝 0) := by
  simp [IsLittleOInProbability]

variable {μ : ∀ k, Measure (Ω k)} {X Y : ∀ k, Ω k → ℝ} {r s : ℕ → ℝ}

private lemma tendsto_zero_of_nonneg_of_le {f g : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hfg : ∀ᶠ k in atTop, f k ≤ g k) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (Eventually.of_forall hf) hfg

private lemma measureReal_le_add_of_subset_union {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E A B : Set Ω} (h : E ⊆ A ∪ B) :
    μ.real E ≤ μ.real A + μ.real B :=
  (measureReal_mono h (measure_ne_top μ _)).trans (measureReal_union_le A B)

/-- Negation stability of `IsLittleOInProbability`. -/
theorem IsLittleOInProbability.neg (hX : IsLittleOInProbability μ X r) :
    IsLittleOInProbability μ (fun k ω ↦ -X k ω) r := by simpa [IsLittleOInProbability] using hX

/-- Rate monotonicity: if `X = o_P(r)` and `|r k| ≤ C * |s k|` eventually, then `X = o_P(s)`. -/
theorem IsLittleOInProbability.mono [∀ k, IsFiniteMeasure (μ k)] {C : ℝ}
    (hX : IsLittleOInProbability μ X r) (hrs : ∀ᶠ k in atTop, |r k| ≤ C * |s k|) :
    IsLittleOInProbability μ X s := fun ε hε ↦ by
  let C' : ℝ := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  refine tendsto_zero_of_nonneg_of_le (fun _ ↦ measureReal_nonneg) ?_
    (hX (ε / C') (div_pos hε hC'))
  filter_upwards [hrs] with k hk
  refine measureReal_mono fun ω hω ↦ lt_of_le_of_lt ?_ (show ε * |s k| < |X k ω| from hω)
  calc ε / C' * |r k| ≤ ε / C' * (C * |s k|) := by gcongr
    _ ≤ ε / C' * (C' * |s k|) := by gcongr; exact le_max_left C 1
    _ = ε * |s k| := by field_simp [hC'.ne']

/-- Additive closure of `IsLittleOInProbability` at a common rate `r`. -/
theorem IsLittleOInProbability.add [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbability μ X r) (hY : IsLittleOInProbability μ Y r) :
    IsLittleOInProbability μ (fun k ω ↦ X k ω + Y k ω) r := fun ε hε ↦ by
  refine tendsto_zero_of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun k ↦ measureReal_le_add_of_subset_union fun ω hω ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
  linarith [abs_add_le (X k ω) (Y k ω), show ε * |r k| < |X k ω + Y k ω| from hω]

/-- Difference closure of `IsLittleOInProbability` at a common rate `r`. -/
theorem IsLittleOInProbability.sub [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbability μ X r) (hY : IsLittleOInProbability μ Y r) :
    IsLittleOInProbability μ (fun k ω ↦ X k ω - Y k ω) r := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

/-- Scalar-multiplication closure of `IsLittleOInProbability`. -/
theorem IsLittleOInProbability.smul (c : ℝ) (hX : IsLittleOInProbability μ X r) :
    IsLittleOInProbability μ (fun k ω ↦ c * X k ω) r := fun ε hε ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [not_lt_of_ge (mul_nonneg hε.le (abs_nonneg _))]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    simpa only [abs_mul, ← div_lt_iff₀' hc_pos, div_mul_eq_mul_div] using
      hX (ε / |c|) (div_pos hε hc_pos)

/-- Product absorption `O_P(r) * o_P(s) = o_P(r * s)`. -/
theorem IsBigOInProbability.mul_isLittleOInProbability [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProbability μ X r) (hY : IsLittleOInProbability μ Y s) :
    IsLittleOInProbability μ (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) := fun ε hε ↦ by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨M, hM, htailX⟩ := hX (δ / 3) (by positivity)
  filter_upwards
    [(Metric.tendsto_nhds.mp (hY (ε / M) (div_pos hε hM))) (δ / 3) (by positivity)]
    with k hkY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hkY ⊢
  have hsub : {ω | ε * |r k * s k| < |X k ω * Y k ω|} ⊆
      {ω | M * |r k| < |X k ω|} ∪ {ω | (ε / M) * |s k| < |Y k ω|} := fun ω hω ↦ by
    by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (mul_nonneg hM.le (abs_nonneg _))
    have heq : (M * |r k|) * ((ε / M) * |s k|) = ε * |r k * s k| := by
      rw [abs_mul]; field_simp [hM.ne']
    linarith [abs_mul (X k ω) (Y k ω) ▸ show ε * |r k * s k| < |X k ω * Y k ω| from hω]
  exact (measureReal_le_add_of_subset_union hsub).trans_lt (by linarith [htailX k])

/-- Symmetric product absorption `o_P(r) * O_P(s) = o_P(r * s)`. -/
theorem IsLittleOInProbability.mul_isBigOInProbability [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbability μ X r) (hY : IsBigOInProbability μ Y s) :
    IsLittleOInProbability μ (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) := by
  simpa only [mul_comm] using hY.mul_isLittleOInProbability hX

/-- Product closure `o_P(r) * o_P(s) = o_P(r * s)` under finite measures. -/
theorem IsLittleOInProbability.mul [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbability μ X r) (hY : IsLittleOInProbability μ Y s) :
    IsLittleOInProbability μ (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) := fun ε hε ↦ by
  refine tendsto_zero_of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun k ↦ measureReal_le_add_of_subset_union fun ω hω ↦ ?_)
    (by simpa using
          (hX (Real.sqrt ε) (Real.sqrt_pos.mpr hε)).add
            (hY (Real.sqrt ε) (Real.sqrt_pos.mpr hε)))
  by_contra hmem; simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
  have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (by positivity)
  have heq : (Real.sqrt ε * |r k|) * (Real.sqrt ε * |s k|) = ε * |r k * s k| := by
    rw [abs_mul, mul_mul_mul_comm, Real.mul_self_sqrt hε.le]
  linarith [abs_mul (X k ω) (Y k ω) ▸ show ε * |r k * s k| < |X k ω * Y k ω| from hω]

/-- Rate upgrade `O_P(r) → o_P(s)` whenever `r k / s k → 0` and `s k ≠ 0`. -/
theorem IsBigOInProbability.isLittleOInProbability_of_tendsto_zero [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProbability μ X r) (hr : Tendsto (fun k ↦ r k / s k) atTop (𝓝 0))
    (hs : ∀ k, s k ≠ 0) : IsLittleOInProbability μ X s := fun ε hε ↦ by
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨M, hM, htail⟩ := hX (δ / 2) (half_pos hδ)
  filter_upwards [(Metric.tendsto_nhds.mp hr) (ε / M) (div_pos hε hM)] with k hk
  rw [Real.dist_eq, sub_zero, abs_div] at hk
  have hle_rate : M * |r k| ≤ ε * |s k| := by
    linarith [(div_lt_div_iff₀ (abs_pos.mpr (hs k)) hM).mp hk]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle_rate hω).trans (htail k)).trans_lt
    (half_lt_self hδ)

/-- Convergence to zero in probability `o_P(1)` from `X = O_P(r)` with `r k → 0`. -/
theorem IsBigOInProbability.isLittleOInProbability_one_of_tendsto_zero
    [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsBigOInProbability μ X r) (hr : Tendsto r atTop (𝓝 0)) :
    IsLittleOInProbability μ X (fun _ ↦ 1) :=
  hX.isLittleOInProbability_of_tendsto_zero (by simpa using hr) (fun _ ↦ one_ne_zero)

/-- Every a.e.-measurable `o_P(r)` sequence with nowhere-vanishing rate `r` under finite measures
is `O_P(r)`. -/
theorem IsLittleOInProbability.isBigOInProbability [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbability μ X r) (hmeas : ∀ k, AEMeasurable (X k) (μ k))
    (hr : ∀ k, r k ≠ 0) : IsBigOInProbability μ X r := fun ε hε ↦ by
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp ((Metric.tendsto_nhds.mp (hX 1 zero_lt_one)) ε hε)
  have hfin : ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧ (μ k).real {ω | (m : ℝ) * |r k| < |X k ω|} ≤ ε := by
    intro k; have hr_pos : 0 < |r k| := abs_pos.mpr (hr k)
    let A : ℕ → Set (Ω k) := fun m ↦ {ω | (m : ℝ) * |r k| < |X k ω|}
    have hA_inter : (⋂ m : ℕ, A m) = ∅ := by
      ext ω; simp only [A, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_lt]
      obtain ⟨m, hm⟩ := exists_nat_ge (|X k ω| / |r k|); exact ⟨m, (div_le_iff₀ hr_pos).mp hm⟩
    have htend : Tendsto (fun m ↦ (μ k) (A m)) atTop (𝓝 ((μ k) (⋂ m : ℕ, A m))) :=
      tendsto_measure_iInter_atTop (fun _ ↦ (continuous_abs.measurable.comp_aemeasurable
        (hmeas k)).nullMeasurable measurableSet_Ioi) (fun _ _ hm _ hω ↦ lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hr_pos.le) hω)
        ⟨0, measure_ne_top (μ k) _⟩
    rw [hA_inter, measure_empty] at htend
    have htend_real : Tendsto (fun m ↦ (μ k).real (A m)) atTop (𝓝 0) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htend_real) ε hε)
    have hd := hm (max m 1) (le_max_left m 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hd
    exact ⟨max m 1, le_max_right m 1, hd.le⟩
  choose m _ hm_le using hfin
  let M : ℝ := max 1 (((Finset.range K₀).sup m : ℕ) : ℝ)
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), fun k ↦ ?_⟩
  rcases le_or_gt K₀ k with hk | hk
  · have hk0 := hK₀ k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk0
    exact (measureReal_mono fun ω hω ↦ show (1 : ℝ) * |r k| < |X k ω| from lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (show M * |r k| < |X k ω| from hω)).trans hk0.le
  · have hm_sup : (m k : ℝ) ≤ M :=
      (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_range.mpr hk))).trans (le_max_right _ _)
    exact (measureReal_mono fun ω hω ↦ show (m k : ℝ) * |r k| < |X k ω| from lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hm_sup (abs_nonneg _))
      (show M * |r k| < |X k ω| from hω)).trans (hm_le k)

end LittleOInProbability

/-! ### 2. Separable Hilbert-Space Empirical Mean `L²` Variance and `O_P(n^{-1/2})` Rate -/

section HilbertEmpiricalMean

private lemma integrable_of_integrable_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → E}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    Integrable Z P :=
  (hZ_sq.add (integrable_const 1)).mono' hZ_meas (ae_of_all _ fun ω ↦ by
    rw [Pi.add_apply]; nlinarith [sq_nonneg (‖Z ω‖ - 1), norm_nonneg (Z ω)])

private lemma integral_inner_eq_zero_of_indepFun {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₁ Z₂ : Ω → E} (h_indep : IndepFun Z₁ Z₂ P) (hZ₁ : AEMeasurable Z₁ P)
    (hZ₂ : AEMeasurable Z₂ P) (hZ₁_sq : Integrable (fun ω ↦ ‖Z₁ ω‖ ^ 2) P)
    (hZ₂_sq : Integrable (fun ω ↦ ‖Z₂ ω‖ ^ 2) P) (hmean₂ : ∫ ω, Z₂ ω ∂P = 0) :
    ∫ ω, inner ℝ (Z₁ ω) (Z₂ ω) ∂P = 0 := by
  let φ : E × E → ℝ := fun p ↦ inner ℝ p.1 p.2
  have hφ_cont : Continuous φ := continuous_fst.inner continuous_snd
  have hprod_meas : AEMeasurable (fun ω ↦ (Z₁ ω, Z₂ ω)) P := hZ₁.prodMk hZ₂
  have hmap_prod : P.map (fun ω ↦ (Z₁ ω, Z₂ ω)) = (P.map Z₁).prod (P.map Z₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ₁ hZ₂).mp h_indep
  have hint_prod : Integrable φ ((P.map Z₁).prod (P.map Z₂)) := hmap_prod ▸
    (integrable_map_measure hφ_cont.aestronglyMeasurable hprod_meas).mpr
      ((hZ₁_sq.add hZ₂_sq).mono'
        (hφ_cont.measurable.comp_aemeasurable hprod_meas).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          change |inner ℝ (Z₁ ω) (Z₂ ω)| ≤ ‖Z₁ ω‖ ^ 2 + ‖Z₂ ω‖ ^ 2
          nlinarith [abs_real_inner_le_norm (Z₁ ω) (Z₂ ω), sq_nonneg (‖Z₁ ω‖ - ‖Z₂ ω‖)]))
  have hid_int : Integrable (id : E → E) (P.map Z₂) :=
    (integrable_map_measure aestronglyMeasurable_id hZ₂).mpr
      (integrable_of_integrable_norm_sq hZ₂.aestronglyMeasurable hZ₂_sq)
  have hid_mean : ∫ v : E, v ∂(P.map Z₂) = 0 := by
    change ∫ v : E, id v ∂(P.map Z₂) = 0; rwa [integral_map hZ₂ aestronglyMeasurable_id]
  calc ∫ ω, inner ℝ (Z₁ ω) (Z₂ ω) ∂P
      = ∫ p, φ p ∂(P.map (fun ω ↦ (Z₁ ω, Z₂ ω))) :=
        (integral_map hprod_meas hφ_cont.aestronglyMeasurable).symm
    _ = ∫ u, (∫ v, inner ℝ u v ∂(P.map Z₂)) ∂(P.map Z₁) := by
        rw [hmap_prod, integral_prod φ hint_prod]
    _ = ∫ _ : E, (0 : ℝ) ∂(P.map Z₁) := integral_congr_ae (ae_of_all _ fun u ↦ by
        simpa [hid_mean] using (innerSL ℝ u).integral_comp_comm hid_int)
    _ = 0 := integral_zero _ _

/-- Finite-sample `L²` variance bound for independent Bochner-square-integrable random vectors
in a separable real Hilbert space `E`: if `Y_0, …, Y_{m-1}` have common mean `μ_E` and centered
second moments bounded by `σ ^ 2`, then `E[‖m⁻¹ ∑_i Y_i - μ_E‖²] ≤ σ ^ 2 / m`. -/
theorem integral_norm_smul_sum_sub_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 1 ≤ m) {Y : Fin m → Ω → E} {μ_E : E} {σ : ℝ}
    (h_indep : iIndepFun Y P) (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hY_sq : ∀ i, Integrable (fun ω ↦ ‖Y i ω‖ ^ 2) P)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂P = μ_E)
    (hY_var : ∀ i, ∫ ω, ‖Y i ω - μ_E‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ‖(m : ℝ)⁻¹ • (∑ i : Fin m, Y i ω) - μ_E‖ ^ 2 ∂P ≤ σ ^ 2 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let Z : Fin m → Ω → E := fun i ω ↦ Y i ω - μ_E
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i ↦
    (measurable_id.sub measurable_const).comp_aemeasurable (hY_meas i)
  have hZ_sq : ∀ i, Integrable (fun ω ↦ ‖Z i ω‖ ^ 2) P := fun i ↦
    (((memLp_two_iff_integrable_sq_norm (hY_meas i).aestronglyMeasurable).mpr (hY_sq i)).sub
      (memLp_const μ_E)).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (ae_of_all _ fun ω ↦ by simp [Z])
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i ↦ by
    have hYi := integrable_of_integrable_norm_sq (hY_meas i).aestronglyMeasurable (hY_sq i)
    simp only [Z, integral_sub hYi (integrable_const μ_E), hY_mean i, integral_const,
      probReal_univ, one_smul, sub_self]
  have hinner_int : ∀ i j : Fin m, Integrable (fun ω ↦ inner ℝ (Z i ω) (Z j ω)) P :=
    fun i j ↦ ((hZ_sq i).add (hZ_sq j)).mono'
      ((continuous_fst.inner continuous_snd).measurable.comp_aemeasurable
        ((hZ_meas i).prodMk (hZ_meas j))).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          change |inner ℝ (Z i ω) (Z j ω)| ≤ ‖Z i ω‖ ^ 2 + ‖Z j ω‖ ^ 2
          nlinarith [abs_real_inner_le_norm (Z i ω) (Z j ω), sq_nonneg (‖Z i ω‖ - ‖Z j ω‖)])
  have hpt : ∀ ω, ‖(m : ℝ)⁻¹ • (∑ i : Fin m, Y i ω) - μ_E‖ ^ 2 =
      (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, inner ℝ (Z i ω) (Z j ω) := fun ω ↦ by
    have hsub : (m : ℝ)⁻¹ • (∑ i : Fin m, Y i ω) - μ_E = (m : ℝ)⁻¹ • ∑ i : Fin m, Z i ω := by
      simp only [Z, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne',
        one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _)
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hinner_int i j]
  have hdiag : ∀ i : Fin m, (∫ ω, ∑ j : Fin m, inner ℝ (Z i ω) (Z j ω) ∂P) ≤ σ ^ 2 := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hinner_int i j, Finset.sum_eq_single i]
    · simp_rw [real_inner_self_eq_norm_sq]; exact hY_var i
    · intro j _ hji
      exact integral_inner_eq_zero_of_indepFun ((h_indep.indepFun hji.symm).comp
        (measurable_id.sub measurable_const) (measurable_id.sub measurable_const))
        (hZ_meas i) (hZ_meas j) (hZ_sq i) (hZ_sq j) (hZ_mean j)
    · simp
  calc (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∫ ω, ∑ j : Fin m, inner ℝ (Z i ω) (Z j ω) ∂P
      ≤ (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * σ ^ 2) := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun i _ ↦ hdiag i).trans_eq (by simp)) (sq_nonneg _)
    _ = σ ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']

/-- Uniform `O_P(n_k^{-1/2})` rate for the empirical mean of independent Bochner-square-integrable
random vectors in a separable real Hilbert space `E` under a uniform centered second-moment bound
`σ ^ 2`. -/
theorem isBigOInProbability_norm_empiricalMean_sub
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {n : ℕ → ℕ} (hn : ∀ k, 1 ≤ n k) {Y : ∀ k, Fin (n k) → Ω k → E} {m : ℕ → E} {σ : ℝ}
    (h_indep : ∀ k, iIndepFun (Y k) (P k)) (hY_meas : ∀ k i, AEMeasurable (Y k i) (P k))
    (hY_sq : ∀ k i, Integrable (fun ω ↦ ‖Y k i ω‖ ^ 2) (P k))
    (hY_mean : ∀ k i, ∫ ω, Y k i ω ∂(P k) = m k)
    (hY_var : ∀ k i, ∫ ω, ‖Y k i ω - m k‖ ^ 2 ∂(P k) ≤ σ ^ 2) :
    IsBigOInProbability P
      (fun k ω ↦ ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), Y k i ω) - m k‖)
      (fun k ↦ (Real.sqrt (n k : ℝ))⁻¹) := by
  refine isBigOInProbability_of_second_moment_le (C := σ ^ 2) (fun k ↦ ?_) (fun k ↦ ?_)
  · have hmem : ∀ i : Fin (n k), MemLp (Y k i) 2 (P k) := fun i ↦
      (memLp_two_iff_integrable_sq_norm (hY_meas k i).aestronglyMeasurable).mpr (hY_sq k i)
    have hS : MemLp (fun ω ↦ ‖(n k : ℝ)⁻¹ • (∑ i : Fin (n k), Y k i ω) - m k‖) 2 (P k) :=
      (((memLp_finsetSum Finset.univ fun i _ ↦ hmem i).const_smul (n k : ℝ)⁻¹).sub
        (memLp_const (m k))).norm
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply] using hS.integrable_sq
  · have hbound := integral_norm_smul_sum_sub_sq_le (hm := hn k) (h_indep k)
      (hY_meas k) (hY_sq k) (hY_mean k) (hY_var k)
    rwa [show ((Real.sqrt (n k : ℝ))⁻¹) ^ 2 = (n k : ℝ)⁻¹ by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg (n k))], ← div_eq_mul_inv]

end HilbertEmpiricalMean

end ProbabilityTheory
