module

public import PaperLib.Probability.MarkovianBSDEDiffusion.MildContraction

/-!
# Mild Backward Semigroup Stability, Comparison, Dynamic Programming, and Strong Feller Continuity

Building on `PaperLib.Probability.MarkovianBSDEDiffusion.MildContraction`, this module
establishes quantitative exponential perturbation stability (depending solely on the second
driver's Lipschitz constant `L`), exponential a priori bounds, global monotone comparison, Markov
dynamic programming across intermediate maturities, and spatial continuity prior to maturity under
`ProbabilityTheory.IsStrongFellerPathFamily` (together with a constant-path discontinuity
counterexample on `ℝ`) for bounded mild BSDE solutions.

## Main declarations

* `ProbabilityTheory.IsBSDEMildSolution.abs_sub_le`,
  `ProbabilityTheory.abs_bsdeMildSolution_sub_le`,
  `ProbabilityTheory.abs_bsdeMildSolution_le`.
* `ProbabilityTheory.IsBSDEMildSolution.le`,
  `ProbabilityTheory.bsdeMildSolution_le_bsdeMildSolution`.
* `ProbabilityTheory.IsBSDEMildSolution.eq_intermediate_mild`,
  `ProbabilityTheory.bsdeMildSolution_eq_intermediate_mild`.
* `ProbabilityTheory.IsBSDEMildSolution.continuous_spatial`,
  `ProbabilityTheory.continuous_bsdeMildSolution`,
  `ProbabilityTheory.bsdeMildSolution_constPathLaw_zero_driver`,
  `ProbabilityTheory.not_continuous_bsdeMildSolution_constPathLaw_Ici`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Analytical and path-integrability helpers -/

section AnalyticalAndPathHelpers

private lemma stability_envelope_integral_le {L τ εΦ εg : ℝ} (hL : 0 ≤ L) (hεg : 0 ≤ εg) :
    εΦ + εg * τ + L * (∫ s in (0 : ℝ)..τ, Real.exp (L * (τ - s)) * (εΦ + εg * (τ - s))) ≤
      Real.exp (L * τ) * (εΦ + εg * τ) := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  · let F (s : ℝ) : ℝ := -(Real.exp (L * (τ - s)) * (L * εΦ + L * εg * (τ - s) - εg) / L ^ 2)
    have hderiv : ∀ s ∈ uIcc 0 τ,
        HasDerivAt F (Real.exp (L * (τ - s)) * (εΦ + εg * (τ - s))) s := fun s _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ L * (τ - s)) (-L) s := by
        convert ((hasDerivAt_const s τ).sub (hasDerivAt_id' s)).const_mul L using 1; ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ L * εΦ + L * εg * (τ - s) - εg) (-L * εg) s := by
        convert ((((hasDerivAt_const s τ).sub (hasDerivAt_id' s)).const_mul
          (L * εg)).const_add (L * εΦ)).sub_const εg using 1; ring
      convert ((hd1.exp.mul hd2).div_const (L ^ 2)).neg using 1
      field_simp [hL0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
    have hF_sub : F τ - F 0 =
        (Real.exp (L * τ) * (L * εΦ + L * εg * τ - εg) - (L * εΦ - εg)) / L ^ 2 := by
      dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero]; ring
    rw [hF_sub]
    have hkey : εΦ + εg * τ +
        L * ((Real.exp (L * τ) * (L * εΦ + L * εg * τ - εg) - (L * εΦ - εg)) / L ^ 2) =
        Real.exp (L * τ) * (εΦ + εg * τ) - (εg / L) * (Real.exp (L * τ) - (L * τ + 1)) := by
      field_simp [hL0]; ring
    linarith [mul_nonneg (div_nonneg hεg hL) (sub_nonneg.mpr (Real.add_one_le_exp (L * τ)))]

private lemma intervalIntegral_split_zero {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume 0 b) :
    (∫ s in (0 : ℝ)..b, f s) = (∫ s in (0 : ℝ)..a, f s) + ∫ s in a..b, f s :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_right hab))
    (hf.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha))).symm

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

private lemma prod_integrable_of_ae_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (P : S → Measure C(ℝ≥0, S))
    (hP : IsMarkovPathLawFamily P) {K : α × C(ℝ≥0, S) → ℝ} (hK_meas : Measurable K)
    {B : ℝ} (s : Set α) (hs : MeasurableSet s) [IsFiniteMeasure (μ.restrict s)]
    (hK_bdd : ∀ a ∈ s, ∀ ω : C(ℝ≥0, S), |K (a, ω)| ≤ B) (x : S) :
    Integrable K ((μ.restrict s).prod (P x)) := by
  have := hP.isProbabilityMeasure x
  have : IsFiniteMeasure ((μ.restrict s).prod (P x)) := inferInstance
  refine Integrable.mono' (integrable_const B) hK_meas.aestronglyMeasurable ?_
  rw [Measure.ae_prod_iff_ae_ae]
  · exact (ae_restrict_mem hs).mono fun a ha ↦
      Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hK_bdd a ha ω
  · exact measurableSet_le hK_meas.norm measurable_const

end AnalyticalAndPathHelpers

/-! ### Quantitative stability, monotone comparison, dynamic programming, and regularity -/

section StabilityComparisonAndRegularity

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- Predicate-level quantitative stability of bounded mild BSDE solutions via invariant-envelope
Picard iteration (requiring no Lipschitz or zero-value bound on `g₁`): if `hu₁` and `hu₂` solve
`IsBSDEMildSolution` for `(Φ₁, g₁)` and `(Φ₂, g₂)` with `|Φ₁ - Φ₂| ≤ εΦ`,
`|g₁ s y (u₁ s y) - g₂ s y (u₁ s y)| ≤ εg` for `s ≤ T`, and `g₂` uniformly `L`-Lipschitz in `y`
(`L ≥ 0`), then `|u₁ t x - u₂ t x| ≤ exp (L * (T - t)) * (εΦ + εg * (T - t))` for `t ≤ T`. -/
theorem IsBSDEMildSolution.abs_sub_le {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0}
    {Φ₁ Φ₂ : S → ℝ} {MΦ₂ εΦ : ℝ}
    (hΦ₁_meas : Measurable Φ₁)
    (hΦ₂_meas : Measurable Φ₂) (hΦ₂_bdd : ∀ y : S, |Φ₂ y| ≤ MΦ₂)
    (hΦ_diff : ∀ y : S, |Φ₁ y - Φ₂ y| ≤ εΦ)
    {g₁ g₂ : ℝ≥0 → S → ℝ → ℝ}
    (hg₁_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₁ p.1 p.2.1 p.2.2))
    (hg₂_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₂ p.1 p.2.1 p.2.2))
    {M₀₂ L εg : ℝ} (hL : 0 ≤ L)
    (hg₂_zero : ∀ s ≤ T, ∀ y : S, |g₂ s y 0| ≤ M₀₂)
    (hg₂_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g₂ s y z₁ - g₂ s y z₂| ≤ L * |z₁ - z₂|)
    {u₁ u₂ : ℝ≥0 → S → ℝ}
    (hu₁ : IsBSDEMildSolution P T Φ₁ g₁ u₁)
    (hu₂ : IsBSDEMildSolution P T Φ₂ g₂ u₂)
    (hg_diff : ∀ s ≤ T, ∀ y : S, |g₁ s y (u₁ s y) - g₂ s y (u₁ s y)| ≤ εg)
    {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    |u₁ t x - u₂ t x| ≤
      Real.exp (L * ((T - t : ℝ≥0) : ℝ)) * (εΦ + εg * ((T - t : ℝ≥0) : ℝ)) := by
  have hεΦ : 0 ≤ εΦ := (abs_nonneg _).trans (hΦ_diff x)
  have hεg : 0 ≤ εg := (abs_nonneg _).trans (hg_diff t ht x)
  have hΦ₁_bdd : ∀ y : S, |Φ₁ y| ≤ εΦ + |MΦ₂| := fun y ↦ by
    have h1 : |Φ₁ y| ≤ |Φ₁ y - Φ₂ y| + |Φ₂ y| := by simpa using abs_add_le (Φ₁ y - Φ₂ y) (Φ₂ y)
    linarith [hΦ_diff y, (hΦ₂_bdd y).trans (le_abs_self MΦ₂)]
  obtain ⟨C₁, _, hu₁_bdd⟩ := hu₁.exists_bound
  have hg₁u_meas : Measurable (Function.uncurry fun s y ↦ g₁ s y (u₁ s y)) :=
    hg₁_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hu₁.measurable))
  have hg₁u_bdd : ∀ s ≤ T, ∀ y : S, |g₁ s y (u₁ s y)| ≤ εg + (|M₀₂| + |L| * |C₁|) := fun s hs y ↦ by
    have h1 : |g₁ s y (u₁ s y)| ≤ |g₁ s y (u₁ s y) - g₂ s y (u₁ s y)| + |g₂ s y (u₁ s y)| := by
      simpa using abs_add_le (g₁ s y (u₁ s y) - g₂ s y (u₁ s y)) (g₂ s y (u₁ s y))
    have h2 := (abs_bsdeDriver_le_of_lipschitz hg₂_zero hg₂_lip hs y (u₁ s y)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        ((hu₁_bdd s hs y).trans (le_abs_self C₁)) (abs_nonneg L)) _)
    linarith [hg_diff s hs y]
  let α : ℝ := L + 1
  let W (r : ℝ≥0) : ℝ := Real.exp (L * ((T - r : ℝ≥0) : ℝ)) * (εΦ + εg * ((T - r : ℝ≥0) : ℝ))
  let Env : Set (lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) :=
    {w | w ∈ bsdeBieleckiSet (S := S) ∧
      ∀ (r : ℝ≥0) (y : S), |u₁ r y - bsdeBieleckiUnweight T α w r y| ≤ W r}
  have hEnv_closed : IsClosed Env := isClosed_bsdeBieleckiSet_inter
    (Q := fun v ↦ ∀ (r : ℝ≥0) (y : S), |u₁ r y - v r y| ≤ W r) T α fun wseq wlim hQ hpt r y ↦
    le_of_tendsto ((tendsto_const_nhds.sub ((hpt (r, y)).const_mul _)).abs)
      (Filter.Eventually.of_forall fun n ↦ hQ n r y)
  have hMaps_B := mapsTo_bsdeBieleckiMap hP T hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero hg₂_lip α
  have hMaps_Env : MapsTo (bsdeBieleckiMap P T Φ₂ g₂ α) Env Env := by
    intro w ⟨hw_meas, hw_env⟩; refine ⟨hMaps_B hw_meas, fun r y ↦ ?_⟩
    have := hP.isProbabilityMeasure y
    rw [bsdeBieleckiUnweight_bsdeBieleckiMap hP T hΦ₂_bdd hL hg₂_zero hg₂_lip α hw_meas,
      hu₁.eq_bsdeMildOp r y]
    rcases le_or_gt T r with hr | hr
    · rw [bsdeMildOp_of_ge_eq hP hr, bsdeMildOp_of_ge_eq hP hr]
      dsimp only [W]; rw [tsub_eq_zero_of_le hr]; simp [hΦ_diff y]
    · have hr_le : r ≤ T := hr.le
      let τ : ℝ := ((T - r : ℝ≥0) : ℝ); have hτ_nn : 0 ≤ τ := NNReal.coe_nonneg _
      have hterm_diff : |(∫ ω, Φ₁ (ω (T - r)) ∂P y) - (∫ ω, Φ₂ (ω (T - r)) ∂P y)| ≤ εΦ := by
        rw [← integral_sub (hP.integrable_eval_of_bdd hΦ₁_meas hΦ₁_bdd (T - r) y)
          (hP.integrable_eval_of_bdd hΦ₂_meas hΦ₂_bdd (T - r) y)]
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const (μ := P y)
            (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hΦ_diff _))
      let Cw := Real.exp (|α| * (T : ℝ)) * ‖w‖
      have hg₂w_meas : Measurable (Function.uncurry fun s z ↦
          g₂ s z (bsdeBieleckiUnweight T α w s z)) :=
        hg₂_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk
          (measurable_bsdeBieleckiUnweight T α hw_meas)))
      have hg₂w_bdd : ∀ s ≤ T, ∀ z : S,
          |g₂ s z (bsdeBieleckiUnweight T α w s z)| ≤ |M₀₂| + |L| * |Cw| := fun s hs z ↦
        (abs_bsdeDriver_le_of_lipschitz hg₂_zero hg₂_lip hs z _).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left
            ((abs_bsdeBieleckiUnweight_le T α w s z).trans (le_abs_self Cw)) (abs_nonneg L)) _)
      have hint1 := hP.intervalIntegrable_integral_profile hg₁u_meas hg₁u_bdd hr_le y
      have hint2 := hP.intervalIntegrable_integral_profile hg₂w_meas hg₂w_bdd hr_le y
      have hdrv_diff : |(∫ s in (0 : ℝ)..τ,
            ∫ ω, g₁ (r + Real.toNNReal s) (ω (Real.toNNReal s))
              (u₁ (r + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y) -
          (∫ s in (0 : ℝ)..τ,
            ∫ ω, g₂ (r + Real.toNNReal s) (ω (Real.toNNReal s))
              (bsdeBieleckiUnweight T α w (r + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P y)| ≤
          εg * τ + L * ∫ s in (0 : ℝ)..τ, Real.exp (L * (τ - s)) * (εΦ + εg * (τ - s)) := by
        rw [← intervalIntegral.integral_sub hint1 hint2, ← Real.norm_eq_abs]
        have hrhs_eq : εg * τ + L * (∫ s in (0 : ℝ)..τ,
            Real.exp (L * (τ - s)) * (εΦ + εg * (τ - s))) =
            ∫ s in (0 : ℝ)..τ, (εg + L * (Real.exp (L * (τ - s)) * (εΦ + εg * (τ - s)))) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) 0 τ),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm τ εg,
            intervalIntegral.integral_const_mul]
        rw [hrhs_eq]
        refine (intervalIntegral.norm_integral_le_integral_norm hτ_nn).trans
          (intervalIntegral.integral_mono_on hτ_nn (hint1.sub hint2).norm
            (Continuous.intervalIntegrable (by fun_prop) 0 τ) fun s ⟨hs0, hsτ⟩ ↦ ?_)
        have hs_le : Real.toNNReal s ≤ T - r := Real.toNNReal_le_iff_le_coe.mpr hsτ
        have hrs : r + Real.toNNReal s ≤ T := (le_tsub_iff_left hr_le).mp hs_le
        have hcoe_sub : ((T - (r + Real.toNNReal s) : ℝ≥0) : ℝ) = τ - s := by
          rw [tsub_add_eq_tsub_tsub, NNReal.coe_sub hs_le, Real.coe_toNNReal s hs0]
        rw [← integral_sub
          (hP.integrable_eval_of_bdd
            (f := fun z ↦ g₁ (r + Real.toNNReal s) z (u₁ (r + Real.toNNReal s) z))
            (hg₁u_meas.comp (measurable_prodMk_left (m := inferInstance)))
            (hg₁u_bdd _ hrs) (Real.toNNReal s) y)
          (hP.integrable_eval_of_bdd
            (f := fun z ↦ g₂ (r + Real.toNNReal s) z
              (bsdeBieleckiUnweight T α w (r + Real.toNNReal s) z))
            (hg₂w_meas.comp (measurable_prodMk_left (m := inferInstance)))
            (hg₂w_bdd _ hrs) (Real.toNNReal s) y)]
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ ?_)).trans_eq
          (by rw [probReal_univ, mul_one])
        rw [Real.norm_eq_abs]
        let r' := r + Real.toNNReal s; let z' := ω (Real.toNNReal s)
        have hd2 := (hg₂_lip r' hrs z' (u₁ r' z') (bsdeBieleckiUnweight T α w r' z')).trans
          (mul_le_mul_of_nonneg_left (hw_env r' z') hL)
        have hW_eq : W r' = Real.exp (L * (τ - s)) * (εΦ + εg * (τ - s)) := by
          dsimp only [W]; rw [hcoe_sub]
        rw [hW_eq] at hd2
        linarith [_root_.abs_sub_le (g₁ r' z' (u₁ r' z')) (g₂ r' z' (u₁ r' z'))
          (g₂ r' z' (bsdeBieleckiUnweight T α w r' z')), hg_diff r' hrs z']
      rw [bsdeMildOp_apply, bsdeMildOp_apply, add_sub_add_comm]
      exact (abs_add_le _ _).trans ((add_le_add hterm_diff hdrv_diff).trans
        (by linarith [stability_envelope_integral_le (τ := τ) (εΦ := εΦ) hL hεg]))
  obtain ⟨w₁, hw₁_meas, -, hunw1⟩ := exists_mem_bsdeBieleckiSet_unweight_eq
    (T := T) (α := α) hu₁.measurable hu₁_bdd
    (fun s hs y ↦ by rw [hu₁.eq_of_ge hP hs y]; exact hΦ₁_bdd y)
  have hw₁_env : w₁ ∈ Env := ⟨hw₁_meas, fun r y ↦ by rw [hunw1, sub_self, abs_zero]; positivity⟩
  obtain ⟨v₂, hv₂_sol, w₂, hw₂_env, rfl⟩ :=
    exists_isBSDEMildSolution_of_mapsTo_bsdeBieleckiMap (Sub := Env) hP T hΦ₂_meas hΦ₂_bdd
      hg₂_meas hL hg₂_zero hg₂_lip (fun _ hw ↦ hw.1) hEnv_closed hMaps_Env hw₁_env
  have hv₂_eq : bsdeBieleckiUnweight T (L + 1) w₂ = u₂ :=
    (eq_bsdeMildSolution_of_isBSDEMildSolution hP hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero hg₂_lip
      hv₂_sol).trans
      (eq_bsdeMildSolution_of_isBSDEMildSolution hP hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero hg₂_lip
        hu₂).symm
  rw [← hv₂_eq]
  exact hw₂_env.2 t x

/-- Quantitative stability of bounded mild BSDE solutions: if `g₁` is `L₁`-Lipschitz (`L₁ ≥ 0`),
`g₂` is `L`-Lipschitz (`L ≥ 0`), `|Φ₁ - Φ₂| ≤ εΦ` on `S`, and
`|g₁ s y (u₁ s y) - g₂ s y (u₁ s y)| ≤ εg` on `[0, T] × S`, then for all `t ≤ T` and `x : S`,
`|bsdeMildSolution P T Φ₁ g₁ t x - bsdeMildSolution P T Φ₂ g₂ t x|` is bounded by
`exp (L * (T - t)) * (εΦ + εg * (T - t))` with exponential rate `L` depending solely on `g₂`. -/
theorem abs_bsdeMildSolution_sub_le {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0}
    {Φ₁ Φ₂ : S → ℝ} {MΦ₁ MΦ₂ εΦ : ℝ}
    (hΦ₁_meas : Measurable Φ₁) (hΦ₁_bdd : ∀ y : S, |Φ₁ y| ≤ MΦ₁)
    (hΦ₂_meas : Measurable Φ₂) (hΦ₂_bdd : ∀ y : S, |Φ₂ y| ≤ MΦ₂)
    (hΦ_diff : ∀ y : S, |Φ₁ y - Φ₂ y| ≤ εΦ)
    {g₁ g₂ : ℝ≥0 → S → ℝ → ℝ}
    (hg₁_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₁ p.1 p.2.1 p.2.2))
    (hg₂_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₂ p.1 p.2.1 p.2.2))
    {M₀₁ M₀₂ L₁ L εg : ℝ} (hL₁ : 0 ≤ L₁) (hL : 0 ≤ L)
    (hg₁_zero : ∀ s ≤ T, ∀ y : S, |g₁ s y 0| ≤ M₀₁)
    (hg₁_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g₁ s y z₁ - g₁ s y z₂| ≤ L₁ * |z₁ - z₂|)
    (hg₂_zero : ∀ s ≤ T, ∀ y : S, |g₂ s y 0| ≤ M₀₂)
    (hg₂_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g₂ s y z₁ - g₂ s y z₂| ≤ L * |z₁ - z₂|)
    (hg_diff : ∀ s ≤ T, ∀ y : S,
      |g₁ s y (bsdeMildSolution P T Φ₁ g₁ s y) -
        g₂ s y (bsdeMildSolution P T Φ₁ g₁ s y)| ≤ εg)
    {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    |bsdeMildSolution P T Φ₁ g₁ t x - bsdeMildSolution P T Φ₂ g₂ t x| ≤
      Real.exp (L * ((T - t : ℝ≥0) : ℝ)) * (εΦ + εg * ((T - t : ℝ≥0) : ℝ)) :=
  (isBSDEMildSolution_bsdeMildSolution hP T hΦ₁_meas hΦ₁_bdd hg₁_meas hL₁ hg₁_zero
    hg₁_lip).abs_sub_le hP hΦ₁_meas hΦ₂_meas hΦ₂_bdd hΦ_diff hg₁_meas hg₂_meas hL hg₂_zero
    hg₂_lip (isBSDEMildSolution_bsdeMildSolution hP T hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero
      hg₂_lip) hg_diff ht x

/-- Exponential a priori bound for `bsdeMildSolution P T Φ g`: for all `t ≤ T` and `x : S`,
`|bsdeMildSolution P T Φ g t x| ≤ exp (L * (T - t)) * (MΦ + M₀ * (T - t))`. -/
theorem abs_bsdeMildSolution_le {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0} {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ s ≤ T, ∀ y : S, |g s y 0| ≤ M₀)
    (hg_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g s y z₁ - g s y z₂| ≤ L * |z₁ - z₂|)
    {t : ℝ≥0} (ht : t ≤ T) (x : S) :
    |bsdeMildSolution P T Φ g t x| ≤
      Real.exp (L * ((T - t : ℝ≥0) : ℝ)) * (MΦ + M₀ * ((T - t : ℝ≥0) : ℝ)) := by
  have h0_sol : IsBSDEMildSolution P T (fun _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) :=
    IsBSDEMildSolution.mk measurable_const ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
      fun _ _ ↦ by simp [bsdeMildOp_apply]
  have hstab := h0_sol.abs_sub_le hP measurable_const hΦ_meas hΦ_bdd
    (fun y ↦ by simpa using hΦ_bdd y) measurable_const hg_meas hL hg_zero hg_lip
    (isBSDEMildSolution_bsdeMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero hg_lip)
    (fun s hs y ↦ by simpa using hg_zero s hs y) ht x
  rwa [zero_sub, abs_neg] at hstab

/-- Predicate-level monotone comparison principle for bounded mild BSDE solutions (requiring no
Lipschitz hypothesis on `g₁`): if `hu₁` and `hu₂` solve `IsBSDEMildSolution` for `(Φ₁, g₁)` and
`(Φ₂, g₂)` with `Φ₁ ≤ Φ₂`, `|g₁ s y (u₁ s y)| ≤ M₁`, `g₁ s y (u₁ s y) ≤ g₂ s y (u₁ s y)`, and
`z ↦ g₂ s y z` nondecreasing and `L`-Lipschitz (`L ≥ 0`), then `u₁ t x ≤ u₂ t x` for all `t, x`. -/
theorem IsBSDEMildSolution.le {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0}
    {Φ₁ Φ₂ : S → ℝ} {MΦ₁ MΦ₂ : ℝ}
    (hΦ₁_meas : Measurable Φ₁) (hΦ₁_bdd : ∀ y : S, |Φ₁ y| ≤ MΦ₁)
    (hΦ₂_meas : Measurable Φ₂) (hΦ₂_bdd : ∀ y : S, |Φ₂ y| ≤ MΦ₂)
    (hΦ_le : ∀ y : S, Φ₁ y ≤ Φ₂ y)
    {g₁ g₂ : ℝ≥0 → S → ℝ → ℝ}
    (hg₁_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₁ p.1 p.2.1 p.2.2))
    (hg₂_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₂ p.1 p.2.1 p.2.2))
    {M₁ M₀₂ L : ℝ} (hL : 0 ≤ L)
    (hg₂_zero : ∀ s ≤ T, ∀ y : S, |g₂ s y 0| ≤ M₀₂)
    (hg₂_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g₂ s y z₁ - g₂ s y z₂| ≤ L * |z₁ - z₂|)
    {u₁ u₂ : ℝ≥0 → S → ℝ}
    (hu₁ : IsBSDEMildSolution P T Φ₁ g₁ u₁)
    (hu₂ : IsBSDEMildSolution P T Φ₂ g₂ u₂)
    (hg₁_bdd : ∀ s ≤ T, ∀ y : S, |g₁ s y (u₁ s y)| ≤ M₁)
    (hg_le : ∀ s ≤ T, ∀ y : S, g₁ s y (u₁ s y) ≤ g₂ s y (u₁ s y))
    (hg₂_mono : ∀ s ≤ T, ∀ y : S, Monotone (g₂ s y))
    (t : ℝ≥0) (x : S) :
    u₁ t x ≤ u₂ t x := by
  obtain ⟨C₁, _, hu₁_bdd⟩ := hu₁.exists_bound
  have hg₁u_meas : Measurable (Function.uncurry fun s y ↦ g₁ s y (u₁ s y)) :=
    hg₁_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hu₁.measurable))
  let α : ℝ := L + 1
  let Cone : Set (lp (fun _ : ℝ≥0 × S ↦ ℝ) ∞) :=
    {w | w ∈ bsdeBieleckiSet (S := S) ∧
      ∀ (r : ℝ≥0) (y : S), u₁ r y ≤ bsdeBieleckiUnweight T α w r y}
  have hCone_closed : IsClosed Cone := isClosed_bsdeBieleckiSet_inter
    (Q := fun v ↦ ∀ (r : ℝ≥0) (y : S), u₁ r y ≤ v r y) T α fun wseq wlim hQ hpt r y ↦
    ge_of_tendsto ((hpt (r, y)).const_mul _) (Filter.Eventually.of_forall fun n ↦ hQ n r y)
  have hMaps_B := mapsTo_bsdeBieleckiMap hP T hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero hg₂_lip α
  have hMaps_Cone : MapsTo (bsdeBieleckiMap P T Φ₂ g₂ α) Cone Cone := by
    intro w ⟨hw_meas, hw_cone⟩; refine ⟨hMaps_B hw_meas, fun r y ↦ ?_⟩
    have := hP.isProbabilityMeasure y
    rw [bsdeBieleckiUnweight_bsdeBieleckiMap hP T hΦ₂_bdd hL hg₂_zero hg₂_lip α hw_meas,
      hu₁.eq_bsdeMildOp r y]
    rcases le_or_gt T r with hr | hr
    · rw [bsdeMildOp_of_ge_eq hP hr, bsdeMildOp_of_ge_eq hP hr]; exact hΦ_le y
    · have hr_le : r ≤ T := hr.le
      let τ : ℝ := ((T - r : ℝ≥0) : ℝ); have hτ_nn : 0 ≤ τ := NNReal.coe_nonneg _
      have hterm_le : (∫ ω, Φ₁ (ω (T - r)) ∂P y) ≤ ∫ ω, Φ₂ (ω (T - r)) ∂P y :=
        integral_mono (hP.integrable_eval_of_bdd hΦ₁_meas hΦ₁_bdd (T - r) y)
          (hP.integrable_eval_of_bdd hΦ₂_meas hΦ₂_bdd (T - r) y) fun _ ↦ hΦ_le _
      let Cw := Real.exp (|α| * (T : ℝ)) * ‖w‖
      have hg₂w_meas : Measurable (Function.uncurry fun s z ↦
          g₂ s z (bsdeBieleckiUnweight T α w s z)) :=
        hg₂_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk
          (measurable_bsdeBieleckiUnweight T α hw_meas)))
      have hg₂w_bdd : ∀ s ≤ T, ∀ z : S,
          |g₂ s z (bsdeBieleckiUnweight T α w s z)| ≤ |M₀₂| + |L| * |Cw| := fun s hs z ↦
        (abs_bsdeDriver_le_of_lipschitz hg₂_zero hg₂_lip hs z _).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left
            ((abs_bsdeBieleckiUnweight_le T α w s z).trans (le_abs_self Cw)) (abs_nonneg L)) _)
      have hint1 := hP.intervalIntegrable_integral_profile hg₁u_meas hg₁_bdd hr_le y
      have hint2 := hP.intervalIntegrable_integral_profile hg₂w_meas hg₂w_bdd hr_le y
      have hdrv_le := intervalIntegral.integral_mono_on hτ_nn hint1 hint2 fun s ⟨_, hsτ⟩ ↦ by
        have hrs : r + Real.toNNReal s ≤ T :=
          (le_tsub_iff_left hr_le).mp (Real.toNNReal_le_iff_le_coe.mpr hsτ)
        exact integral_mono
          (hP.integrable_eval_of_bdd (hg₁u_meas.comp (measurable_prodMk_left (m := inferInstance)))
            (hg₁_bdd _ hrs) (Real.toNNReal s) y)
          (hP.integrable_eval_of_bdd (hg₂w_meas.comp (measurable_prodMk_left (m := inferInstance)))
            (hg₂w_bdd _ hrs) (Real.toNNReal s) y)
          fun _ ↦ (hg_le _ hrs _).trans (hg₂_mono _ hrs _ (hw_cone _ _))
      rw [bsdeMildOp_apply, bsdeMildOp_apply]; exact add_le_add hterm_le hdrv_le
  obtain ⟨w₁, hw₁_meas, -, hunw1⟩ := exists_mem_bsdeBieleckiSet_unweight_eq
    (T := T) (α := α) hu₁.measurable hu₁_bdd
    (fun s hs y ↦ by rw [hu₁.eq_of_ge hP hs y]; exact hΦ₁_bdd y)
  obtain ⟨v₂, hv₂_sol, w₂, hw₂_cone, rfl⟩ :=
    exists_isBSDEMildSolution_of_mapsTo_bsdeBieleckiMap (Sub := Cone) hP T hΦ₂_meas hΦ₂_bdd
      hg₂_meas hL hg₂_zero hg₂_lip (fun _ hw ↦ hw.1) hCone_closed hMaps_Cone
      ⟨hw₁_meas, fun r y ↦ by rw [hunw1]⟩
  have hv₂_eq : bsdeBieleckiUnweight T (L + 1) w₂ = u₂ :=
    (eq_bsdeMildSolution_of_isBSDEMildSolution hP hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero hg₂_lip
      hv₂_sol).trans
      (eq_bsdeMildSolution_of_isBSDEMildSolution hP hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero hg₂_lip
        hu₂).symm
  rw [← hv₂_eq]
  exact hw₂_cone.2 t x

/-- Monotone comparison principle for bounded mild BSDE solutions: if `g₁` is `L₁`-Lipschitz
(`L₁ ≥ 0`), `g₂` is `L`-Lipschitz (`L ≥ 0`), `Φ₁ ≤ Φ₂` on `S`,
`g₁ s y (u₁ s y) ≤ g₂ s y (u₁ s y)` for `s ≤ T`, and `z ↦ g₂ s y z` is nondecreasing for `s ≤ T`,
then `bsdeMildSolution P T Φ₁ g₁ t x ≤ bsdeMildSolution P T Φ₂ g₂ t x` for all `t : ℝ≥0` and
`x : S`. -/
theorem bsdeMildSolution_le_bsdeMildSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0}
    {Φ₁ Φ₂ : S → ℝ} {MΦ₁ MΦ₂ : ℝ}
    (hΦ₁_meas : Measurable Φ₁) (hΦ₁_bdd : ∀ y : S, |Φ₁ y| ≤ MΦ₁)
    (hΦ₂_meas : Measurable Φ₂) (hΦ₂_bdd : ∀ y : S, |Φ₂ y| ≤ MΦ₂)
    (hΦ_le : ∀ y : S, Φ₁ y ≤ Φ₂ y)
    {g₁ g₂ : ℝ≥0 → S → ℝ → ℝ}
    (hg₁_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₁ p.1 p.2.1 p.2.2))
    (hg₂_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g₂ p.1 p.2.1 p.2.2))
    {M₀₁ M₀₂ L₁ L : ℝ} (hL₁ : 0 ≤ L₁) (hL : 0 ≤ L)
    (hg₁_zero : ∀ s ≤ T, ∀ y : S, |g₁ s y 0| ≤ M₀₁)
    (hg₁_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g₁ s y z₁ - g₁ s y z₂| ≤ L₁ * |z₁ - z₂|)
    (hg₂_zero : ∀ s ≤ T, ∀ y : S, |g₂ s y 0| ≤ M₀₂)
    (hg₂_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g₂ s y z₁ - g₂ s y z₂| ≤ L * |z₁ - z₂|)
    (hg_le : ∀ s ≤ T, ∀ y : S,
      g₁ s y (bsdeMildSolution P T Φ₁ g₁ s y) ≤ g₂ s y (bsdeMildSolution P T Φ₁ g₁ s y))
    (hg₂_mono : ∀ s ≤ T, ∀ y : S, Monotone (g₂ s y))
    (t : ℝ≥0) (x : S) :
    bsdeMildSolution P T Φ₁ g₁ t x ≤ bsdeMildSolution P T Φ₂ g₂ t x := by
  have hu₁ := isBSDEMildSolution_bsdeMildSolution hP T hΦ₁_meas hΦ₁_bdd hg₁_meas hL₁ hg₁_zero
    hg₁_lip
  obtain ⟨C₁, _, hu₁_bdd⟩ := hu₁.exists_bound
  exact hu₁.le hP hΦ₁_meas hΦ₁_bdd hΦ₂_meas hΦ₂_bdd hΦ_le hg₁_meas hg₂_meas hL hg₂_zero hg₂_lip
    (isBSDEMildSolution_bsdeMildSolution hP T hΦ₂_meas hΦ₂_bdd hg₂_meas hL hg₂_zero hg₂_lip)
    (fun s hs y ↦ (abs_bsdeDriver_le_of_lipschitz hg₁_zero hg₁_lip hs y _).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left
        ((hu₁_bdd s hs y).trans (le_abs_self C₁)) (abs_nonneg L₁)) _))
    hg_le hg₂_mono t x

/-- Markov dynamic programming across intermediate maturities `r ∈ [t, T]` for any bounded mild
BSDE solution `u`: `u t x = bsdeMildOp P r (u r) g u t x`. -/
theorem IsBSDEMildSolution.eq_intermediate_mild {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0} {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hg_zero : ∀ s ≤ T, ∀ y : S, |g s y 0| ≤ M₀)
    (hg_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g s y z₁ - g s y z₂| ≤ L * |z₁ - z₂|)
    {u : ℝ≥0 → S → ℝ} (hu : IsBSDEMildSolution P T Φ g u)
    {t r : ℝ≥0} (htr : t ≤ r) (hrT : r ≤ T) (x : S) :
    u t x = bsdeMildOp P r (u r) g u t x := by
  have := hP.isProbabilityMeasure x
  obtain ⟨C, _, hu_bdd⟩ := hu.exists_bound
  have htT : t ≤ T := htr.trans hrT
  let h : ℝ≥0 := r - t
  have hhR_le : (h : ℝ) ≤ ((T - t : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr (tsub_le_tsub_right hrT t)
  have h0h : (0 : ℝ) ≤ (h : ℝ) := NNReal.coe_nonneg h
  let H_term : C(ℝ≥0, S) → ℝ := fun ω' ↦ Φ (ω' (T - r))
  have hmk_term := hP.markov_integral h x (G := fun _ ↦ (1 : ℝ)) (H := H_term) measurable_const
    (hΦ_meas.comp (ContinuousMap.measurable_eval (T - r)))
    (M₁ := 1) (M₂ := MΦ) (fun _ ↦ by norm_num) (fun ω' ↦ hΦ_bdd (ω' (T - r)))
  have hterm_eq : (∫ ω, Φ (ω (T - t)) ∂P x) = ∫ ω, (∫ ω', Φ (ω' (T - r)) ∂P (ω h)) ∂P x := by
    have hsub_tr : (T - r) + h = T - t := NNReal.coe_injective (by
      dsimp only [h]; rw [NNReal.coe_add, NNReal.coe_sub hrT, NNReal.coe_sub htr,
        NNReal.coe_sub htT]; ring)
    have hlhs : (fun ω : C(ℝ≥0, S) ↦ Φ (ω (T - t))) = fun ω ↦ (1 : ℝ) * H_term (pathShift h ω) := by
      ext ω; simp [H_term, hsub_tr]
    rw [hlhs, hmk_term]; simp [H_term]
  have hgu_meas : Measurable (Function.uncurry fun s y ↦ g s y (u s y)) :=
    hg_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hu.measurable))
  have hgu_bdd : ∀ s ≤ T, ∀ y : S, |g s y (u s y)| ≤ |M₀| + |L| * |C| := fun s hs y ↦
    (abs_bsdeDriver_le_of_lipschitz hg_zero hg_lip hs y (u s y)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ((hu_bdd s hs y).trans (le_abs_self C)) (abs_nonneg L)) _)
  have hint_full := hP.intervalIntegrable_integral_profile hgu_meas hgu_bdd htT x
  have hsplit := intervalIntegral_split_zero h0h hhR_le hint_full
  let K : ℝ × C(ℝ≥0, S) → ℝ := fun p ↦
    ∫ ω', g (r + Real.toNNReal p.1) (ω' (Real.toNNReal p.1))
      (u (r + Real.toNNReal p.1) (ω' (Real.toNNReal p.1))) ∂P (p.2 h)
  have hshift_int : (∫ s in (h : ℝ)..((T - t : ℝ≥0) : ℝ),
        ∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
          (u (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) =
      ∫ τ in (0 : ℝ)..((T - r : ℝ≥0) : ℝ), ∫ ω, K (τ, ω) ∂P x := by
    have h0_add : (0 : ℝ) + (h : ℝ) = (h : ℝ) := zero_add _
    have hTr_add : ((T - r : ℝ≥0) : ℝ) + (h : ℝ) = ((T - t : ℝ≥0) : ℝ) := by
      dsimp only [h]; rw [NNReal.coe_sub hrT, NNReal.coe_sub htr, NNReal.coe_sub htT]; ring
    rw [← h0_add, ← hTr_add, ← intervalIntegral.integral_comp_add_right
      (fun s ↦ ∫ ω, g (t + Real.toNNReal s) (ω (Real.toNNReal s))
        (u (t + Real.toNNReal s) (ω (Real.toNNReal s))) ∂P x) (h : ℝ)]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_nonneg _), mem_Ioc] at hτ
    have hrτ : r + Real.toNNReal τ ≤ T :=
      (le_tsub_iff_left hrT).mp (Real.toNNReal_le_iff_le_coe.mpr hτ.2)
    have htoNN : Real.toNNReal (τ + (h : ℝ)) = Real.toNNReal τ + h := by
      rw [Real.toNNReal_add hτ.1.le h0h, Real.toNNReal_coe]
    have hthτ : t + (Real.toNNReal τ + h) = r + Real.toNNReal τ := by
      rw [add_comm (Real.toNNReal τ) h, ← add_assoc, add_tsub_cancel_of_le htr]
    let H_drv : C(ℝ≥0, S) → ℝ := fun ω' ↦
      g (r + Real.toNNReal τ) (ω' (Real.toNNReal τ))
        (u (r + Real.toNNReal τ) (ω' (Real.toNNReal τ)))
    have hev : Measurable (fun ω' : C(ℝ≥0, S) ↦ ω' (Real.toNNReal τ)) :=
      ContinuousMap.measurable_eval _
    have hmk_drv := hP.markov_integral h x (G := fun _ ↦ (1 : ℝ)) (H := H_drv) measurable_const
      ((hgu_meas.comp (measurable_prodMk_left (m := inferInstance))).comp hev)
      (M₁ := 1) (M₂ := |M₀| + |L| * |C|) (fun _ ↦ by norm_num) (fun _ ↦ hgu_bdd _ hrτ _)
    have hlhs : (fun ω : C(ℝ≥0, S) ↦ g (t + Real.toNNReal (τ + (h : ℝ)))
          (ω (Real.toNNReal (τ + (h : ℝ))))
          (u (t + Real.toNNReal (τ + (h : ℝ))) (ω (Real.toNNReal (τ + (h : ℝ)))))) =
        fun ω ↦ (1 : ℝ) * H_drv (pathShift h ω) := by ext ω; rw [htoNN, hthτ, one_mul]; rfl
    change (∫ ω, g (t + Real.toNNReal (τ + (h : ℝ))) (ω (Real.toNNReal (τ + (h : ℝ))))
        (u (t + Real.toNNReal (τ + (h : ℝ))) (ω (Real.toNNReal (τ + (h : ℝ))))) ∂P x) =
      ∫ ω, K (τ, ω) ∂P x
    rw [hlhs, hmk_drv]; simp [H_drv, K]
  have hK_meas : Measurable K := by
    have hev : Measurable (fun z : ℝ × S × C(ℝ≥0, S) ↦ z.2.2 (Real.toNNReal z.1)) :=
      (continuous_eval.comp continuous_swap).measurable.comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd.snd)
    have htm : Measurable (fun z : ℝ × S × C(ℝ≥0, S) ↦ r + Real.toNNReal z.1) :=
      measurable_const.add (measurable_real_toNNReal.comp measurable_fst)
    exact (measurable_integral_pathLaw hP (hgu_meas.comp (htm.prodMk hev))).comp
      (measurable_fst.prodMk ((ContinuousMap.measurable_eval h).comp measurable_snd))
  have hK_int : Integrable K
      ((volume.restrict (Ioc (0 : ℝ) ((T - r : ℝ≥0) : ℝ))).prod (P x)) :=
    prod_integrable_of_ae_bound volume P hP hK_meas (B := |M₀| + |L| * |C|)
      (Ioc (0 : ℝ) ((T - r : ℝ≥0) : ℝ)) measurableSet_Ioc
      (fun τ hτ ω ↦ by
        have := hP.isProbabilityMeasure (ω h)
        have hrτ : r + Real.toNNReal τ ≤ T :=
          (le_tsub_iff_left hrT).mp (Real.toNNReal_le_iff_le_coe.mpr hτ.2)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
          norm_integral_le_of_norm_le_const (μ := P (ω h))
            (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hgu_bdd _ hrτ _))) x
  have hswap : (∫ τ in (0 : ℝ)..((T - r : ℝ≥0) : ℝ), ∫ ω, K (τ, ω) ∂P x) =
      ∫ ω, (∫ τ in (0 : ℝ)..((T - r : ℝ≥0) : ℝ), K (τ, ω)) ∂P x := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), integral_integral_swap hK_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change (∫ τ in Ioc 0 ((T - r : ℝ≥0) : ℝ), K (τ, ω)) =
      ∫ τ in (0 : ℝ)..((T - r : ℝ≥0) : ℝ), K (τ, ω)
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
  have hterm_int : Integrable (fun ω : C(ℝ≥0, S) ↦ ∫ ω', Φ (ω' (T - r)) ∂P (ω h)) (P x) := by
    have hm := (measurable_integral_pathLaw hP
      (F := fun q : Unit × S × C(ℝ≥0, S) ↦ Φ (q.2.2 (T - r)))
      (hΦ_meas.comp ((ContinuousMap.measurable_eval (T - r)).comp measurable_snd.snd))).comp
      (measurable_prodMk_left (x := ()))
    refine Integrable.mono' (integrable_const |MΦ|)
      (hm.comp (ContinuousMap.measurable_eval h)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have := hP.isProbabilityMeasure (ω h)
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦
      (Real.norm_eq_abs _).trans_le ((hΦ_bdd _).trans (le_abs_self MΦ)))).trans_eq
      (by rw [probReal_univ, mul_one])
  have hK_omega_int : Integrable
      (fun ω : C(ℝ≥0, S) ↦ ∫ τ in (0 : ℝ)..((T - r : ℝ≥0) : ℝ), K (τ, ω)) (P x) := by
    convert hK_int.integral_prod_right using 1
    ext ω; rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
  rw [hu.eq_bsdeMildOp t x, bsdeMildOp_apply, hterm_eq, hsplit, hshift_int, hswap]
  have hcomb : (∫ ω, (∫ ω', Φ (ω' (T - r)) ∂P (ω h)) ∂P x) +
      (∫ ω, (∫ τ in (0 : ℝ)..((T - r : ℝ≥0) : ℝ), K (τ, ω)) ∂P x) = ∫ ω, u r (ω h) ∂P x := by
    rw [← integral_add hterm_int hK_omega_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (hu.eq_bsdeMildOp r (ω h)).symm)
  rw [bsdeMildOp_apply]; linarith

/-- Markov dynamic programming across intermediate maturities `r ∈ [t, T]` for
`bsdeMildSolution P T Φ g`. -/
theorem bsdeMildSolution_eq_intermediate_mild {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) {T : ℝ≥0} {Φ : S → ℝ} {MΦ : ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ s ≤ T, ∀ y : S, |g s y 0| ≤ M₀)
    (hg_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g s y z₁ - g s y z₂| ≤ L * |z₁ - z₂|)
    {t r : ℝ≥0} (htr : t ≤ r) (hrT : r ≤ T) (x : S) :
    bsdeMildSolution P T Φ g t x =
      bsdeMildOp P r (bsdeMildSolution P T Φ g r) g (bsdeMildSolution P T Φ g) t x :=
  (isBSDEMildSolution_bsdeMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero
    hg_lip).eq_intermediate_mild hP hΦ_meas hΦ_bdd hg_meas hg_zero hg_lip htr hrT x

private lemma continuous_truncated_bsde_integral {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (hSF : IsStrongFellerPathFamily P)
    {T : ℝ≥0} {w : ℝ≥0 → S → ℝ} (hw_meas : Measurable (Function.uncurry w))
    {B : ℝ} (hB : 0 ≤ B) (hw_bdd : ∀ r ≤ T, ∀ y : S, |w r y| ≤ B)
    {t δ : ℝ≥0} (ht : t ≤ T) (hδ_pos : 0 < δ) (hδ_le : δ ≤ T - t) :
    Continuous (fun x ↦ ∫ s in (δ : ℝ)..((T - t : ℝ≥0) : ℝ),
      ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) := by
  let η : ℝ≥0 := δ / 2
  let τ : ℝ≥0 := T - t
  have hδτ : (δ : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr hδ_le
  let K : ℝ × S → ℝ := fun p ↦
    ∫ ω', w (t + Real.toNNReal p.1) (ω' (Real.toNNReal p.1 - η)) ∂P p.2
  have hK_meas : Measurable K := measurable_integral_pathLaw hP
    (hw_meas.comp ((measurable_const.add (measurable_real_toNNReal.comp measurable_fst)).prodMk
      ((continuous_eval.comp continuous_swap).measurable.comp
        (((measurable_real_toNNReal.comp measurable_fst).sub measurable_const).prodMk
          measurable_snd.snd))))
  have hK_bdd : ∀ s ∈ Ioc (δ : ℝ) (τ : ℝ), ∀ y : S, |K (s, y)| ≤ B := fun s hs y ↦ by
    have := hP.isProbabilityMeasure y
    have hts : t + Real.toNNReal s ≤ T :=
      (le_tsub_iff_left ht).mp (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := P y)
        (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (hw_bdd _ hts _))
  let ψ (y : S) : ℝ := ∫ s in Ioc (δ : ℝ) (τ : ℝ), K (s, y)
  have hψ_meas : Measurable ψ := by
    have heq_ψ : ψ = fun y ↦ ∫ s : ℝ,
        {q : S × ℝ | q.2 ∈ Ioc (δ : ℝ) (τ : ℝ)}.indicator (fun q ↦ K (q.2, q.1)) (y, s) := by
      ext y; dsimp only [ψ]; rw [← integral_indicator measurableSet_Ioc]; congr 1
    rw [heq_ψ]
    have hInd : Measurable ({q : S × ℝ | q.2 ∈ Ioc (δ : ℝ) (τ : ℝ)}.indicator
        (fun q ↦ K (q.2, q.1))) :=
      (hK_meas.comp measurable_swap).indicator (measurableSet_Ioc.preimage measurable_snd)
    exact hInd.stronglyMeasurable.integral_prod_right'.measurable
  have hψ_bdd : ∀ y : S, |ψ y| ≤ (τ : ℝ) * B := fun y ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ K (s, y)) (C := B) (a := (δ : ℝ)) (b := (τ : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le hδτ] at hs; rw [Real.norm_eq_abs]; exact hK_bdd s hs y
    rw [intervalIntegral.integral_of_le hδτ, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hδτ)] at hle
    linarith [mul_le_mul_of_nonneg_right (sub_le_self (τ : ℝ) (NNReal.coe_nonneg δ)) hB]
  have hI_eq : (fun x ↦ ∫ s in (δ : ℝ)..(τ : ℝ),
        ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x) = fun x ↦ ∫ ω, ψ (ω η) ∂P x := by
    ext x; have := hP.isProbabilityMeasure x
    have hF_int := prod_integrable_of_ae_bound volume P hP (K := fun p ↦ K (p.1, p.2 η))
      (hK_meas.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval η).comp measurable_snd)))
      (Ioc (δ : ℝ) (τ : ℝ)) measurableSet_Ioc (fun s hs ω ↦ hK_bdd s hs (ω η)) x
    have hswap : (∫ ω, ψ (ω η) ∂P x) = ∫ s in Ioc (δ : ℝ) (τ : ℝ), ∫ ω, K (s, ω η) ∂P x :=
      (integral_integral_swap hF_int).symm
    rw [intervalIntegral.integral_of_le hδτ, hswap]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_nn : 0 ≤ s := (NNReal.coe_nonneg _).trans hs.1.le
    have hηs : η ≤ Real.toNNReal s :=
      (NNReal.half_le_self δ).trans ((Real.le_toNNReal_iff_coe_le hs_nn).mpr hs.1.le)
    have hts : t + Real.toNNReal s ≤ T :=
      (le_tsub_iff_left ht).mp (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    let H : C(ℝ≥0, S) → ℝ := fun ω' ↦ w (t + Real.toNNReal s) (ω' (Real.toNNReal s - η))
    have hmk := hP.markov_integral η x (G := fun _ ↦ (1 : ℝ)) (H := H) measurable_const
      ((hw_meas.comp (measurable_prodMk_left (m := inferInstance))).comp
        (ContinuousMap.measurable_eval (Real.toNNReal s - η)))
      (M₁ := 1) (M₂ := B) (fun _ ↦ by norm_num) (fun _ ↦ hw_bdd _ hts _)
    have hshift_eq : (fun ω : C(ℝ≥0, S) ↦ w (t + Real.toNNReal s) (ω (Real.toNNReal s))) =
        fun ω ↦ (1 : ℝ) * H (pathShift η ω) := by ext ω; simp [H, tsub_add_cancel_of_le hηs]
    rw [hshift_eq, hmk]; simp [K, H]
  rw [hI_eq]; exact hSF.continuous_integral (div_pos hδ_pos zero_lt_two) hψ_meas hψ_bdd

/-- Spatial continuity prior to maturity under `IsStrongFellerPathFamily P`: for any bounded mild
BSDE solution `u` and every `t < T`, the spatial slice `x ↦ u t x` is continuous on `S`. -/
theorem IsBSDEMildSolution.continuous_spatial {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (hSF : IsStrongFellerPathFamily P)
    {T : ℝ≥0} {Φ : S → ℝ} {MΦ : ℝ} (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hg_zero : ∀ s ≤ T, ∀ y : S, |g s y 0| ≤ M₀)
    (hg_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g s y z₁ - g s y z₂| ≤ L * |z₁ - z₂|)
    {u : ℝ≥0 → S → ℝ} (hu : IsBSDEMildSolution P T Φ g u)
    {t : ℝ≥0} (ht : t < T) :
    Continuous (fun x ↦ u t x) := by
  obtain ⟨C, _, hu_bdd⟩ := hu.exists_bound
  let τ : ℝ≥0 := T - t
  have hτ_pos : 0 < τ := tsub_pos_of_lt ht
  let w (r : ℝ≥0) (y : S) : ℝ := g r y (u r y)
  have hw_meas : Measurable (Function.uncurry w) :=
    hg_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk hu.measurable))
  let B : ℝ := |M₀| + |L| * |C|
  have hB : 0 ≤ B := by positivity
  have hw_bdd : ∀ r ≤ T, ∀ y : S, |w r y| ≤ B := fun r hr y ↦
    (abs_bsdeDriver_le_of_lipschitz hg_zero hg_lip hr y (u r y)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left ((hu_bdd r hr y).trans (le_abs_self C)) (abs_nonneg L)) _)
  have hfun_eq : (fun x ↦ u t x) = fun x ↦ (∫ ω, Φ (ω τ) ∂P x) + ∫ s in (0 : ℝ)..(τ : ℝ),
      ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x := by
    ext x; rw [hu.eq_bsdeMildOp t x, bsdeMildOp_apply]
  rw [hfun_eq]; refine (hSF.continuous_integral hτ_pos hΦ_meas hΦ_bdd).add ?_
  let δ (n : ℕ) : ℝ≥0 := τ / (n + 2)
  let I (x : S) : ℝ := ∫ s in (0 : ℝ)..(τ : ℝ),
    ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x
  let Iapp (n : ℕ) (x : S) : ℝ := ∫ s in (δ n : ℝ)..(τ : ℝ),
    ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x
  have hδ_le (n : ℕ) : δ n ≤ τ := div_le_self zero_le (by norm_cast; omega)
  have hcont_app (n : ℕ) : Continuous (Iapp n) :=
    continuous_truncated_bsde_integral hP hSF hw_meas hB hw_bdd ht.le
      (div_pos hτ_pos (by positivity)) (hδ_le n)
  have hunif : TendstoUniformly Iapp I Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have htend : Filter.Tendsto (fun n : ℕ ↦ ((τ : ℝ) / ((n : ℝ) + 2)) * B)
        Filter.atTop (𝓝 0) := by
      convert (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)).const_mul (τ : ℝ)).mul_const B using 1
      · ext n; dsimp only [Function.comp_apply]; push_cast; ring
      · congr 1; ring
    filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn x
    have := hP.isProbabilityMeasure x
    have hint_all := hP.intervalIntegrable_integral_profile hw_meas hw_bdd ht.le x
    have hδτ : (δ n : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr (hδ_le n)
    have h0δ : (0 : ℝ) ≤ (δ n : ℝ) := NNReal.coe_nonneg _
    have hsplit := (intervalIntegral_split_zero h0δ hδτ hint_all).symm
    have hdiff_eq : I x - Iapp n x = ∫ s in (0 : ℝ)..(δ n : ℝ),
        ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x := by
      dsimp only [I, Iapp] at hsplit ⊢; linarith
    rw [Real.dist_eq, hdiff_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ ∫ ω, w (t + Real.toNNReal s) (ω (Real.toNNReal s)) ∂P x)
      (C := B) (a := 0) (b := (δ n : ℝ)) fun s hs ↦ by
        rw [uIoc_of_le h0δ, mem_Ioc] at hs
        have hts : t + Real.toNNReal s ≤ T :=
          (le_tsub_iff_left ht.le).mp ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (hδ_le n))
        exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦
          (Real.norm_eq_abs _).trans_le (hw_bdd _ hts _))).trans_eq
          (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0δ] at hle
    have hδ_coe : ((δ n : ℝ≥0) : ℝ) = (τ : ℝ) / ((n : ℝ) + 2) := by dsimp only [δ]; push_cast; rfl
    rw [hδ_coe] at hle ⊢; linarith
  exact hunif.continuous (Filter.Eventually.of_forall hcont_app).frequently

/-- Spatial continuity of `bsdeMildSolution P T Φ g` prior to maturity (`t < T`) when `P` satisfies
both `IsMarkovPathLawFamily P` and `IsStrongFellerPathFamily P`. -/
theorem continuous_bsdeMildSolution {P : S → Measure C(ℝ≥0, S)}
    (hP : IsMarkovPathLawFamily P) (hSF : IsStrongFellerPathFamily P)
    {T : ℝ≥0} {Φ : S → ℝ} {MΦ : ℝ} (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    {g : ℝ≥0 → S → ℝ → ℝ} (hg_meas : Measurable (fun p : ℝ≥0 × S × ℝ ↦ g p.1 p.2.1 p.2.2))
    {M₀ L : ℝ} (hL : 0 ≤ L) (hg_zero : ∀ s ≤ T, ∀ y : S, |g s y 0| ≤ M₀)
    (hg_lip : ∀ s ≤ T, ∀ (y : S) (z₁ z₂ : ℝ), |g s y z₁ - g s y z₂| ≤ L * |z₁ - z₂|)
    {t : ℝ≥0} (ht : t < T) :
    Continuous (fun x ↦ bsdeMildSolution P T Φ g t x) :=
  (isBSDEMildSolution_bsdeMildSolution hP T hΦ_meas hΦ_bdd hg_meas hL hg_zero
    hg_lip).continuous_spatial hP hSF hΦ_meas hΦ_bdd hg_meas hg_zero hg_lip ht

/-- For the deterministic constant-path Markov family `constPathLaw` on a `T₁` Borel space `S` and
zero driver `g = 0`, any bounded Borel-measurable terminal payoff `Φ` produces the time-independent
mild solution `bsdeMildSolution constPathLaw T Φ 0 t x = Φ x`. -/
theorem bsdeMildSolution_constPathLaw_zero_driver [T1Space S] (T : ℝ≥0)
    {Φ : S → ℝ} {MΦ : ℝ} (hΦ_meas : Measurable Φ) (hΦ_bdd : ∀ y : S, |Φ y| ≤ MΦ)
    (t : ℝ≥0) (x : S) :
    bsdeMildSolution (constPathLaw (S := S)) T Φ 0 t x = Φ x := by
  have hsol : IsBSDEMildSolution (constPathLaw (S := S)) T Φ 0 (fun _ y ↦ Φ y) := by
    refine IsBSDEMildSolution.mk (hΦ_meas.comp measurable_snd)
      ⟨MΦ, (abs_nonneg _).trans (hΦ_bdd x), fun _ _ y ↦ hΦ_bdd y⟩ fun s y ↦ ?_
    rw [bsdeMildOp_zero_driver, constPathLaw_def,
      integral_dirac' (fun ω : C(ℝ≥0, S) ↦ Φ (ω (T - s))) _
        (hΦ_meas.comp (ContinuousMap.measurable_eval (T - s))).stronglyMeasurable,
      ContinuousMap.const_apply]
  have heq := eq_bsdeMildSolution_of_isBSDEMildSolution
    (isMarkovPathLawFamily_constPathLaw (S := S)) hΦ_meas hΦ_bdd measurable_const
    (L := 0) le_rfl (M₀ := 0) (fun _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) hsol
  exact (congr_fun (congr_fun heq t) x).symm

end StabilityComparisonAndRegularity

/-! ### Sharpness of strong Feller hypothesis on `ℝ` -/

section ConstantPathCounterexampleReal

/-- Sharpness of the strong Feller hypothesis: for the deterministic constant-path Markov family
`constPathLaw` on `ℝ`, maturity `T = 1`, discontinuous bounded Borel payoff
`Φ = (Set.Ici (0 : ℝ)).indicator 1`, and zero driver `g = 0`, the spatial slice of
`bsdeMildSolution` at `t = 0 < 1` is not continuous on `ℝ`. -/
theorem not_continuous_bsdeMildSolution_constPathLaw_Ici :
    ¬ Continuous (fun x : ℝ ↦
      bsdeMildSolution (constPathLaw (S := ℝ)) 1 ((Ici (0 : ℝ)).indicator 1) 0 0 x) := by
  intro hcont
  let Φ : ℝ → ℝ := (Ici (0 : ℝ)).indicator 1
  have hΦ_meas : Measurable Φ := measurable_const.indicator measurableSet_Ici
  have hΦ_bdd : ∀ y : ℝ, |Φ y| ≤ 1 := fun y ↦ by by_cases hy : y ∈ Ici (0 : ℝ) <;> simp [Φ, hy]
  have heq : (fun x : ℝ ↦ bsdeMildSolution (constPathLaw (S := ℝ)) 1 Φ 0 0 x) = Φ := by
    ext x; exact bsdeMildSolution_constPathLaw_zero_driver 1 hΦ_meas hΦ_bdd 0 x
  change Continuous (fun x : ℝ ↦ bsdeMildSolution (constPathLaw (S := ℝ)) 1 Φ 0 0 x) at hcont
  rw [heq] at hcont
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hlim : Filter.Tendsto Φ (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := hΦ0 ▸ hcont.continuousAt
  have hneg : Filter.Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hval : (fun n : ℕ ↦ Φ (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ (0 : ℝ) := by
    ext n; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Φ, indicator_apply, mem_Ici, Pi.one_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    linarith [div_pos one_pos hpos]
  have hzero : Filter.Tendsto (fun n : ℕ ↦ Φ (-(1 / ((n : ℝ) + 1)))) Filter.atTop (𝓝 (0 : ℝ)) :=
    hval ▸ tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique (hlim.comp hneg) hzero)

end ConstantPathCounterexampleReal

end ProbabilityTheory
