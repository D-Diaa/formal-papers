module

public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bivariate Upper Tail Dependence and Asymptotic Independence

Foundational tail-dependence and residual tail-dependence (asymptotic independence) functionals
for bivariate Borel measures on `ℝ × ℝ`, following Ledford and Tawn's exponential-scale
characterization of bivariate extremal dependence.

## Main declarations

- `ProbabilityTheory.tailDepLevel`, `ProbabilityTheory.tailDepLevel_def`,
  `ProbabilityTheory.tailDepLevel_nonneg`, `ProbabilityTheory.tailDepLevel_le_one`:
  quantile-level upper tail dependence ratio $\chi(p)$ and its `[0, 1]` bounds.
- `ProbabilityTheory.upperTailDepCoeff`, `ProbabilityTheory.upperTailDepCoeff_def`,
  `ProbabilityTheory.upperTailDepCoeff_eq_of_tendsto`,
  `ProbabilityTheory.upperTailDepCoeff_nonneg_of_tendsto`,
  `ProbabilityTheory.upperTailDepCoeff_le_one_of_tendsto`:
  upper tail dependence coefficient $\chi = \lim_{p \uparrow 1} \chi(p)$.
- `ProbabilityTheory.asympIndepLevel`, `ProbabilityTheory.asympIndepLevel_def`,
  `ProbabilityTheory.asympIndepLevel_nonneg`, `ProbabilityTheory.asympIndepLevel_le_one`:
  quantile-level residual tail dependence ratio $\eta(p)$.
- `ProbabilityTheory.asympIndepCoeff`, `ProbabilityTheory.asympIndepCoeff_def`,
  `ProbabilityTheory.asympIndepCoeff_eq_of_tendsto`,
  `ProbabilityTheory.asympIndepCoeff_nonneg_of_tendsto`,
  `ProbabilityTheory.asympIndepCoeff_le_one_of_tendsto`:
  Ledford--Tawn coefficient of tail dependence $\eta = \lim_{p \uparrow 1} \eta(p)$.
- `ProbabilityTheory.expScaleJointSurvival`, `ProbabilityTheory.expScaleJointSurvival_def`,
  `ProbabilityTheory.expScaleJointSurvival_nonneg`,
  `ProbabilityTheory.expScaleJointSurvival_le_exp_neg`,
  `ProbabilityTheory.asympIndepLevel_one_sub_exp`,
  `ProbabilityTheory.tendsto_asympIndepLevel_iff_tendsto_expScale`,
  `ProbabilityTheory.asympIndepCoeff_eq_lim_expScale`:
  standard exponential marginal transformation $p = 1 - e^{-u}$ and equivalence between
  $p \uparrow 1$ and $u \to +\infty$ limits.
- `ProbabilityTheory.tendsto_asympIndepLevel_one_of_tendsto_tailDepLevel_pos`,
  `ProbabilityTheory.asympIndepCoeff_eq_one_of_upperTailDepCoeff_pos`:
  asymptotic dependence ($\chi > 0$) forces $\eta = 1$.
- `ProbabilityTheory.quantile_stdLaplace_one_sub_exp`,
  `ProbabilityTheory.asympIndepCoeff_of_stdLaplace_margins`,
  `ProbabilityTheory.upperTailDepCoeff_prod_stdLaplace`,
  `ProbabilityTheory.asympIndepCoeff_prod_stdLaplace`:
  evaluation on standard Laplace margins and independent product witness ($\chi = 0$, $\eta = 1/2$).
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Quantile-level upper tail dependence -/

/-- Upper tail dependence ratio at quantile level `p ∈ (0, 1)` for a measure `μ` on `ℝ × ℝ`,
defined by $\chi_\mu(p) = \mu\bigl((Q_1(p), \infty) \times (Q_2(p), \infty)\bigr) / (1 - p)$
(and equal to `0` at `p = 1` by division by zero). -/
noncomputable def tailDepLevel (μ : Measure (ℝ × ℝ)) (p : ℝ) : ℝ :=
  μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p)) / (1 - p)

/-- Definitional expansion of `tailDepLevel`. -/
@[simp]
theorem tailDepLevel_def (μ : Measure (ℝ × ℝ)) (p : ℝ) :
    tailDepLevel μ p =
      μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p)) / (1 - p) := by
  rfl

private theorem measureReal_Ioi_quantile_prod_le (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p < 1) :
    μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p)) ≤ 1 - p := by
  have hsub :
      Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p) ⊆
        Prod.fst ⁻¹' Set.Ioi (μ.fst.quantile p) := fun _ hx ↦ hx.1
  calc
    μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p))
      ≤ μ.real (Prod.fst ⁻¹' Set.Ioi (μ.fst.quantile p)) := measureReal_mono hsub
    _ = μ.fst.real (Set.Ioi (μ.fst.quantile p)) := by
      simp [measureReal_def, Measure.fst, Measure.map_apply measurable_fst measurableSet_Ioi]
    _ = 1 - cdf μ.fst (μ.fst.quantile p) :=
      Measure.measureReal_Ioi_eq_one_sub_cdf μ.fst (μ.fst.quantile p)
    _ ≤ 1 - p := sub_le_sub_left (Measure.le_cdf_quantile μ.fst hp) 1

/-- At every level `p ≤ 1`, the upper tail dependence ratio `tailDepLevel μ p` is nonnegative. -/
theorem tailDepLevel_nonneg (μ : Measure (ℝ × ℝ)) {p : ℝ} (hp : p ≤ 1) :
    0 ≤ tailDepLevel μ p := by
  rw [tailDepLevel_def]
  exact div_nonneg measureReal_nonneg (sub_nonneg.mpr hp)

/-- For a probability measure `μ` on `ℝ × ℝ` and every level `p < 1`, the upper tail dependence
ratio `tailDepLevel μ p` is bounded above by `1`. -/
theorem tailDepLevel_le_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] {p : ℝ} (hp : p < 1) :
    tailDepLevel μ p ≤ 1 := by
  rw [tailDepLevel_def, div_le_one (sub_pos.mpr hp)]
  exact measureReal_Ioi_quantile_prod_le μ hp

/-- Upper tail dependence coefficient $\chi = \lim_{p \uparrow 1} \chi_\mu(p)$ of a measure `μ`
on `ℝ × ℝ`. -/
noncomputable def upperTailDepCoeff (μ : Measure (ℝ × ℝ)) : ℝ :=
  Filter.limUnder (𝓝[<] 1) (tailDepLevel μ)

/-- Definitional expansion of `upperTailDepCoeff`. -/
theorem upperTailDepCoeff_def (μ : Measure (ℝ × ℝ)) :
    upperTailDepCoeff μ = Filter.limUnder (𝓝[<] 1) (tailDepLevel μ) := by
  rfl

/-- If `tailDepLevel μ p` converges to `χ` as `p → 1⁻`, then `upperTailDepCoeff μ = χ`. -/
theorem upperTailDepCoeff_eq_of_tendsto {μ : Measure (ℝ × ℝ)} {χ : ℝ}
    (h : Tendsto (tailDepLevel μ) (𝓝[<] 1) (𝓝 χ)) :
    upperTailDepCoeff μ = χ := by
  rw [upperTailDepCoeff_def]
  exact h.limUnder_eq

/-- Whenever `tailDepLevel μ p` converges as `p → 1⁻`, `upperTailDepCoeff μ` is nonnegative. -/
theorem upperTailDepCoeff_nonneg_of_tendsto {μ : Measure (ℝ × ℝ)} {χ : ℝ}
    (h : Tendsto (tailDepLevel μ) (𝓝[<] 1) (𝓝 χ)) :
    0 ≤ upperTailDepCoeff μ := by
  rw [upperTailDepCoeff_eq_of_tendsto h]
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact tailDepLevel_nonneg μ (le_of_lt hp)

/-- For a probability measure `μ` on `ℝ × ℝ`, whenever `tailDepLevel μ p` converges as `p → 1⁻`,
`upperTailDepCoeff μ` is at most `1`. -/
theorem upperTailDepCoeff_le_one_of_tendsto {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {χ : ℝ}
    (h : Tendsto (tailDepLevel μ) (𝓝[<] 1) (𝓝 χ)) :
    upperTailDepCoeff μ ≤ 1 := by
  rw [upperTailDepCoeff_eq_of_tendsto h]
  refine le_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact tailDepLevel_le_one μ hp

/-! ### 2. Residual tail dependence (asymptotic independence) -/

/-- Quantile-level residual tail dependence function
$\eta_\mu(p) = \log(1 - p) / \log \mu\bigl((Q_1(p), \infty) \times (Q_2(p), \infty)\bigr)$
for a measure `μ` on `ℝ × ℝ` (equal to `0` when the joint survival probability is `0` or `1`). -/
noncomputable def asympIndepLevel (μ : Measure (ℝ × ℝ)) (p : ℝ) : ℝ :=
  Real.log (1 - p) /
    Real.log (μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p)))

/-- Definitional expansion of `asympIndepLevel`. -/
theorem asympIndepLevel_def (μ : Measure (ℝ × ℝ)) (p : ℝ) :
    asympIndepLevel μ p =
      Real.log (1 - p) /
        Real.log (μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p))) := by
  rfl

/-- For a probability measure `μ` on `ℝ × ℝ` and every level `p ∈ (0, 1)`, the residual tail
dependence ratio `asympIndepLevel μ p` is nonnegative. -/
theorem asympIndepLevel_nonneg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ asympIndepLevel μ p := by
  rw [asympIndepLevel_def]
  have hnum : Real.log (1 - p) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr hp1.le) (by linarith)
  have hden :
      Real.log (μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p))) ≤ 0 := by
    refine Real.log_nonpos measureReal_nonneg ?_
    exact (measureReal_Ioi_quantile_prod_le μ hp1).trans (by linarith)
  rw [← neg_div_neg_eq]
  exact div_nonneg (neg_nonneg.mpr hnum) (neg_nonneg.mpr hden)

/-- For a probability measure `μ` on `ℝ × ℝ` and every level `p ∈ (0, 1)`, the residual tail
dependence ratio `asympIndepLevel μ p` is at most `1`. -/
theorem asympIndepLevel_le_one (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    asympIndepLevel μ p ≤ 1 := by
  rw [asympIndepLevel_def]
  set s := μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p))
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ)
      (s := Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p))) with hs0 | hspos
  · have hs_eq0 : s = 0 := hs0.symm
    simp [hs_eq0]
  · have hs_le : s ≤ 1 - p := measureReal_Ioi_quantile_prod_le μ hp1
    have hlog_le : Real.log s ≤ Real.log (1 - p) := Real.log_le_log hspos hs_le
    have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg (sub_pos.mpr hp1) (by linarith)
    have hlog_s_neg : Real.log s < 0 := lt_of_le_of_lt hlog_le hlog_neg
    rw [← neg_div_neg_eq, div_le_one (neg_pos.mpr hlog_s_neg)]
    exact neg_le_neg hlog_le

/-- Ledford--Tawn coefficient of tail dependence $\eta = \lim_{p \uparrow 1} \eta_\mu(p)$
of a measure `μ` on `ℝ × ℝ`. -/
noncomputable def asympIndepCoeff (μ : Measure (ℝ × ℝ)) : ℝ :=
  Filter.limUnder (𝓝[<] 1) (asympIndepLevel μ)

/-- Definitional expansion of `asympIndepCoeff`. -/
theorem asympIndepCoeff_def (μ : Measure (ℝ × ℝ)) :
    asympIndepCoeff μ = Filter.limUnder (𝓝[<] 1) (asympIndepLevel μ) := by
  rfl

/-- If `asympIndepLevel μ p` converges to `η` as `p → 1⁻`, then `asympIndepCoeff μ = η`. -/
theorem asympIndepCoeff_eq_of_tendsto {μ : Measure (ℝ × ℝ)} {η : ℝ}
    (h : Tendsto (asympIndepLevel μ) (𝓝[<] 1) (𝓝 η)) :
    asympIndepCoeff μ = η := by
  rw [asympIndepCoeff_def]
  exact h.limUnder_eq

/-- For a probability measure `μ` on `ℝ × ℝ`, whenever `asympIndepLevel μ p` converges as
`p → 1⁻`, `asympIndepCoeff μ` is nonnegative. -/
theorem asympIndepCoeff_nonneg_of_tendsto {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {η : ℝ}
    (h : Tendsto (asympIndepLevel μ) (𝓝[<] 1) (𝓝 η)) :
    0 ≤ asympIndepCoeff μ := by
  rw [asympIndepCoeff_eq_of_tendsto h]
  refine ge_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  exact asympIndepLevel_nonneg μ hp.1 hp.2

/-- For a probability measure `μ` on `ℝ × ℝ`, whenever `asympIndepLevel μ p` converges as
`p → 1⁻`, `asympIndepCoeff μ` is at most `1`. -/
theorem asympIndepCoeff_le_one_of_tendsto {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {η : ℝ}
    (h : Tendsto (asympIndepLevel μ) (𝓝[<] 1) (𝓝 η)) :
    asympIndepCoeff μ ≤ 1 := by
  rw [asympIndepCoeff_eq_of_tendsto h]
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  exact asympIndepLevel_le_one μ hp.1 hp.2

/-! ### 3. Exponential-scale joint survival and limit equivalence -/

/-- Joint upper-orthant survival probability on standard exponential marginal scale `u`,
defined by $\mu\bigl((Q_1(1 - e^{-u}), \infty) \times (Q_2(1 - e^{-u}), \infty)\bigr)$. -/
noncomputable def expScaleJointSurvival (μ : Measure (ℝ × ℝ)) (u : ℝ) : ℝ :=
  μ.real (Set.Ioi (μ.fst.quantile (1 - Real.exp (-u))) ×ˢ
    Set.Ioi (μ.snd.quantile (1 - Real.exp (-u))))

/-- Definitional expansion of `expScaleJointSurvival`. -/
theorem expScaleJointSurvival_def (μ : Measure (ℝ × ℝ)) (u : ℝ) :
    expScaleJointSurvival μ u =
      μ.real (Set.Ioi (μ.fst.quantile (1 - Real.exp (-u))) ×ˢ
        Set.Ioi (μ.snd.quantile (1 - Real.exp (-u)))) := by
  rfl

/-- The exponential-scale joint survival probability is always nonnegative. -/
theorem expScaleJointSurvival_nonneg (μ : Measure (ℝ × ℝ)) (u : ℝ) :
    0 ≤ expScaleJointSurvival μ u :=
  measureReal_nonneg

/-- For a probability measure `μ` on `ℝ × ℝ`, `expScaleJointSurvival μ u ≤ exp(-u)` for all `u`. -/
theorem expScaleJointSurvival_le_exp_neg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (u : ℝ) :
    expScaleJointSurvival μ u ≤ Real.exp (-u) := by
  rw [expScaleJointSurvival_def]
  have hp : 1 - Real.exp (-u) < 1 := sub_lt_self 1 (Real.exp_pos (-u))
  calc
    μ.real (Set.Ioi (μ.fst.quantile (1 - Real.exp (-u))) ×ˢ
        Set.Ioi (μ.snd.quantile (1 - Real.exp (-u))))
      ≤ 1 - (1 - Real.exp (-u)) := measureReal_Ioi_quantile_prod_le μ hp
    _ = Real.exp (-u) := by ring

/-- At quantile level `p = 1 - exp(-u)` with `u > 0`, `asympIndepLevel μ (1 - exp(-u))`
equals `(-u) / log (expScaleJointSurvival μ u)`. -/
theorem asympIndepLevel_one_sub_exp (μ : Measure (ℝ × ℝ)) {u : ℝ} (hu : 0 < u) :
    asympIndepLevel μ (1 - Real.exp (-u)) = (-u) / Real.log (expScaleJointSurvival μ u) := by
  have _ := hu
  rw [asympIndepLevel_def, expScaleJointSurvival_def]
  have h1 : 1 - (1 - Real.exp (-u)) = Real.exp (-u) := by ring
  rw [h1, Real.log_exp]

private theorem tendsto_one_sub_exp_neg_nhdsLT_one :
    Tendsto (fun u : ℝ ↦ 1 - Real.exp (-u)) atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-u)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    simpa only [sub_zero] using hlim
  · exact Eventually.of_forall fun u ↦ sub_lt_self 1 (Real.exp_pos (-u))

private theorem tendsto_neg_log_one_sub_atTop :
    Tendsto (fun p : ℝ ↦ -Real.log (1 - p)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hlim : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub continuousWithinAt_id
      simpa only [sub_self] using hlim
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact sub_pos.mpr hp
  exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)

private theorem map_one_sub_exp_neg_atTop :
    Filter.map (fun u : ℝ ↦ 1 - Real.exp (-u)) atTop = 𝓝[<] (1 : ℝ) := by
  refine le_antisymm tendsto_one_sub_exp_neg_nhdsLT_one ?_
  intro s hs
  rw [Filter.mem_map] at hs
  have hback : ∀ᶠ p in 𝓝[<] (1 : ℝ), -Real.log (1 - p) ∈ {u : ℝ | 1 - Real.exp (-u) ∈ s} :=
    tendsto_neg_log_one_sub_atTop.eventually hs
  filter_upwards [self_mem_nhdsWithin, hback] with p hp hmem
  simp only [neg_neg, Real.exp_log (sub_pos.mpr hp), sub_sub_cancel] at hmem
  exact hmem

/-- Convergence of `asympIndepLevel μ p` as `p → 1⁻` is equivalent to convergence of
`(-u) / log (expScaleJointSurvival μ u)` as `u → +∞`. -/
theorem tendsto_asympIndepLevel_iff_tendsto_expScale (μ : Measure (ℝ × ℝ)) (η : ℝ) :
    Tendsto (asympIndepLevel μ) (𝓝[<] 1) (𝓝 η) ↔
      Tendsto (fun u ↦ (-u) / Real.log (expScaleJointSurvival μ u)) atTop (𝓝 η) := by
  rw [← map_one_sub_exp_neg_atTop, Filter.tendsto_map'_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact asympIndepLevel_one_sub_exp μ hu

/-- The Ledford--Tawn coefficient `asympIndepCoeff μ` equals the exponential-scale limit
`Filter.limUnder atTop (fun u ↦ (-u) / Real.log (expScaleJointSurvival μ u))`. -/
theorem asympIndepCoeff_eq_lim_expScale (μ : Measure (ℝ × ℝ)) :
    asympIndepCoeff μ =
      Filter.limUnder atTop (fun u ↦ (-u) / Real.log (expScaleJointSurvival μ u)) := by
  rw [asympIndepCoeff_def, ← map_one_sub_exp_neg_atTop]
  change Filter.lim (Filter.map (asympIndepLevel μ)
      (Filter.map (fun u : ℝ ↦ 1 - Real.exp (-u)) atTop)) =
    Filter.lim (Filter.map (fun u ↦ (-u) / Real.log (expScaleJointSurvival μ u)) atTop)
  rw [Filter.map_map]
  congr 1
  refine Filter.map_congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact asympIndepLevel_one_sub_exp μ hu

/-! ### 4. Asymptotic dependence implies `η = 1` -/

/-- If `tailDepLevel μ p` converges to `χ > 0` as `p → 1⁻`, then `asympIndepLevel μ p`
converges to `1` as `p → 1⁻`. -/
theorem tendsto_asympIndepLevel_one_of_tendsto_tailDepLevel_pos {μ : Measure (ℝ × ℝ)} {χ : ℝ}
    (hχ : Tendsto (tailDepLevel μ) (𝓝[<] 1) (𝓝 χ)) (hχ_pos : 0 < χ) :
    Tendsto (asympIndepLevel μ) (𝓝[<] 1) (𝓝 1) := by
  have hlog_num : Tendsto (fun p ↦ Real.log (tailDepLevel μ p)) (𝓝[<] 1)
      (𝓝 (Real.log χ)) :=
    (Real.continuousAt_log hχ_pos.ne').tendsto.comp hχ
  have hlog_den : Tendsto (fun p : ℝ ↦ Real.log (1 - p)) (𝓝[<] 1) atBot := by
    have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hlim : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub continuousWithinAt_id
        simpa only [sub_self] using hlim
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact sub_pos.mpr hp
    exact Real.tendsto_log_nhdsGT_zero.comp hsub
  have hratio : Tendsto (fun p ↦ Real.log (tailDepLevel μ p) / Real.log (1 - p)) (𝓝[<] 1) (𝓝 0) :=
    hlog_num.div_atBot hlog_den
  have hdenom :
      Tendsto (fun p ↦ Real.log (tailDepLevel μ p) / Real.log (1 - p) + 1) (𝓝[<] 1) (𝓝 (0 + 1)) :=
    hratio.add tendsto_const_nhds
  rw [zero_add] at hdenom
  have hlim_inv :
      Tendsto (fun p ↦ 1 / (Real.log (tailDepLevel μ p) / Real.log (1 - p) + 1))
        (𝓝[<] 1) (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hdenom one_ne_zero
  rw [div_one] at hlim_inv
  refine hlim_inv.congr' ?_
  have hev_pos : ∀ᶠ p in 𝓝[<] (1 : ℝ), 0 < tailDepLevel μ p :=
    hχ.eventually (eventually_gt_nhds hχ_pos)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_pos] with p hp htd_pos
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have h1p_lt : 1 - p < 1 := by linarith [hp.1]
  have hlog1p_ne : Real.log (1 - p) ≠ 0 := (Real.log_neg h1p_pos h1p_lt).ne
  set s := μ.real (Set.Ioi (μ.fst.quantile p) ×ˢ Set.Ioi (μ.snd.quantile p))
  have hs_eq : s = tailDepLevel μ p * (1 - p) := by
    rw [tailDepLevel_def]
    exact (div_mul_cancel₀ s h1p_pos.ne').symm
  rw [asympIndepLevel_def]
  change 1 / (Real.log (tailDepLevel μ p) / Real.log (1 - p) + 1) =
    Real.log (1 - p) / Real.log s
  rw [hs_eq, Real.log_mul htd_pos.ne' h1p_pos.ne']
  field_simp [hlog1p_ne]

/-- If `tailDepLevel μ p` converges to `χ > 0` as `p → 1⁻`, then `asympIndepCoeff μ = 1`. -/
theorem asympIndepCoeff_eq_one_of_upperTailDepCoeff_pos {μ : Measure (ℝ × ℝ)} {χ : ℝ}
    (hχ : Tendsto (tailDepLevel μ) (𝓝[<] 1) (𝓝 χ)) (hχ_pos : 0 < χ) :
    asympIndepCoeff μ = 1 :=
  asympIndepCoeff_eq_of_tendsto (tendsto_asympIndepLevel_one_of_tendsto_tailDepLevel_pos hχ hχ_pos)

/-! ### 5. Standard Laplace margins and independent product witness -/

private theorem strictMono_cdf_stdLaplace : StrictMono (cdf (laplaceMeasure 0 1)) := by
  intro x y hxy
  rw [cdf_laplaceMeasure_eq zero_lt_one 0 x, cdf_laplaceMeasure_eq zero_lt_one 0 y]
  simp only [sub_zero, div_one]
  split_ifs with hx hy hy
  · linarith [Real.exp_lt_exp.mpr hxy]
  · have hx1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
    have hy1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · exfalso; linarith
  · have hneg : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    linarith

/-- For `u > log 2`, the `1 - exp(-u)` quantile of the standard Laplace law `laplaceMeasure 0 1`
equals `u - log 2`. -/
theorem quantile_stdLaplace_one_sub_exp {u : ℝ} (hu : Real.log 2 < u) :
    (laplaceMeasure 0 1).quantile (1 - Real.exp (-u)) = u - Real.log 2 := by
  have hu_pos : 0 < u := lt_trans (Real.log_pos one_lt_two) hu
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Measure.quantile_eq_of_cdf_eq (laplaceMeasure 0 1)
    (strictMono_cdf_stdLaplace.strictMonoOn _) ?_ ⟨by linarith, by linarith⟩
  rw [cdf_laplaceMeasure_eq zero_lt_one 0 (u - Real.log 2),
    ite_eq_right_iff.mpr (fun hlt ↦ by linarith)]
  simp only [sub_zero, div_one, neg_sub]
  rw [Real.exp_sub, Real.exp_log two_pos, Real.exp_neg]
  ring

private theorem isProbabilityMeasure_of_fst_eq {μ : Measure (ℝ × ℝ)} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hfst : μ.fst = ν) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h1 : μ.fst Set.univ = 1 := by rw [hfst]; exact measure_univ
  rwa [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h1

/-- If `μ` has standard Laplace marginals `laplaceMeasure 0 1` and
`(-u) / log (μ.real (Ioi u ×ˢ Ioi u))` converges to `η` as `u → +∞`, then `asympIndepCoeff μ = η`.
-/
theorem asympIndepCoeff_of_stdLaplace_margins {μ : Measure (ℝ × ℝ)}
    (hfst : μ.fst = laplaceMeasure 0 1) (hsnd : μ.snd = laplaceMeasure 0 1) {η : ℝ}
    (h : Tendsto (fun u ↦ (-u) / Real.log (μ.real (Set.Ioi u ×ˢ Set.Ioi u))) atTop (𝓝 η)) :
    asympIndepCoeff μ = η := by
  have : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_fst_eq hfst
  have hshift :
      Tendsto (fun u ↦ (-(u - Real.log 2)) /
        Real.log (μ.real (Set.Ioi (u - Real.log 2) ×ˢ Set.Ioi (u - Real.log 2))))
        atTop (𝓝 η) :=
    h.comp (tendsto_atTop_add_const_right atTop (-Real.log 2) tendsto_id)
  have hdiff_zero :
      Tendsto (fun u ↦
        (-u) / Real.log (expScaleJointSurvival μ u) -
        (-(u - Real.log 2)) /
          Real.log (μ.real (Set.Ioi (u - Real.log 2) ×ˢ Set.Ioi (u - Real.log 2))))
        atTop (𝓝 0) := by
    have hlog2_div : Tendsto (fun u : ℝ ↦ Real.log 2 / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hlog2_div
    filter_upwards [eventually_gt_atTop (Real.log 2)] with u hu
    have hu_pos : 0 < u := lt_trans (Real.log_pos one_lt_two) hu
    have hsurv_eq :
        expScaleJointSurvival μ u =
          μ.real (Set.Ioi (u - Real.log 2) ×ˢ Set.Ioi (u - Real.log 2)) := by
      rw [expScaleJointSurvival_def, hfst, hsnd, quantile_stdLaplace_one_sub_exp hu]
    rw [hsurv_eq]
    set s := μ.real (Set.Ioi (u - Real.log 2) ×ˢ Set.Ioi (u - Real.log 2))
    have hsub : (-u) / Real.log s - (-(u - Real.log 2)) / Real.log s =
        (-Real.log 2) / Real.log s := by ring
    rw [hsub, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.log_nonneg one_le_two)]
    rcases eq_or_lt_of_le (expScaleJointSurvival_nonneg μ u) with hs0 | hspos
    · rw [hsurv_eq] at hs0
      simp only [← hs0, Real.log_zero, abs_zero, div_zero]
      exact div_nonneg (Real.log_nonneg one_le_two) hu_pos.le
    · rw [hsurv_eq] at hspos
      have hs_le : s ≤ Real.exp (-u) := by
        rw [← hsurv_eq]
        exact expScaleJointSurvival_le_exp_neg μ u
      have hlog_le : Real.log s ≤ -u := by
        calc
          Real.log s ≤ Real.log (Real.exp (-u)) := Real.log_le_log hspos hs_le
          _ = -u := Real.log_exp (-u)
      have hlog_neg : Real.log s < 0 := lt_of_le_of_lt hlog_le (by linarith)
      rw [abs_of_neg hlog_neg]
      exact div_le_div_of_nonneg_left (Real.log_nonneg one_le_two) hu_pos (by linarith)
  have hsum := hdiff_zero.add hshift
  have hexp_lim :
      Tendsto (fun u ↦ (-u) / Real.log (expScaleJointSurvival μ u)) atTop (𝓝 η) := by
    simpa only [sub_add_cancel, zero_add] using hsum
  rw [asympIndepCoeff_eq_lim_expScale]
  exact hexp_lim.limUnder_eq

/-- For the independent product of two standard Laplace laws, the upper tail dependence
coefficient vanishes (`upperTailDepCoeff = 0`). -/
theorem upperTailDepCoeff_prod_stdLaplace :
    upperTailDepCoeff
      ((laplaceMeasure 0 1).prod (laplaceMeasure 0 1)) = 0 := by
  have : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hlim :
      Tendsto (tailDepLevel ((laplaceMeasure 0 1).prod (laplaceMeasure 0 1)))
        (𝓝[<] 1) (𝓝 0) := by
    have h1p : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub continuousWithinAt_id
    rw [sub_self] at h1p
    refine h1p.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    rw [tailDepLevel_def, Measure.fst_prod, Measure.snd_prod, measureReal_def,
      Measure.prod_prod, ENNReal.toReal_mul]
    set q := (laplaceMeasure 0 1).quantile p
    have hsing : (laplaceMeasure 0 1) {q} = 0 := by
      rw [laplaceMeasure_eq_withDensity, withDensity_apply _ (MeasurableSet.singleton q),
        Measure.restrict_singleton, volume_singleton]
      simp
    have hcdf : cdf (laplaceMeasure 0 1) q = p :=
      Measure.cdf_quantile' (laplaceMeasure 0 1) hp.1 hp.2 hsing
    have hmarg : (laplaceMeasure 0 1).real (Set.Ioi q) = 1 - p := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]
    change 1 - p = ((laplaceMeasure 0 1).real (Set.Ioi q) *
      (laplaceMeasure 0 1).real (Set.Ioi q)) / (1 - p)
    rw [hmarg]
    have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
    field_simp [h1p_ne]
  exact upperTailDepCoeff_eq_of_tendsto hlim

/-- For the independent product `(laplaceMeasure 0 1).prod (laplaceMeasure 0 1)`, the upper tail
dependence coefficient is `0` and the Ledford--Tawn coefficient of tail dependence is `1 / 2`. -/
theorem asympIndepCoeff_prod_stdLaplace :
    upperTailDepCoeff ((laplaceMeasure 0 1).prod (laplaceMeasure 0 1)) = 0 ∧
      asympIndepCoeff ((laplaceMeasure 0 1).prod (laplaceMeasure 0 1)) = 1 / 2 := by
  have : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  refine ⟨upperTailDepCoeff_prod_stdLaplace, ?_⟩
  refine asympIndepCoeff_of_stdLaplace_margins Measure.fst_prod Measure.snd_prod ?_
  have hlog4_div : Tendsto (fun u : ℝ ↦ Real.log 4 / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun u : ℝ ↦ 2 + Real.log 4 / u) atTop (𝓝 (2 + 0)) :=
    tendsto_const_nhds.add hlog4_div
  rw [add_zero] at hden
  have hlim : Tendsto (fun u : ℝ ↦ 1 / (2 + Real.log 4 / u)) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.div hden two_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hsurv :
      ((laplaceMeasure 0 1).prod (laplaceMeasure 0 1)).real (Set.Ioi u ×ˢ Set.Ioi u) =
        Real.exp (-(2 * u)) / 4 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    change (laplaceMeasure 0 1).real (Set.Ioi u) * (laplaceMeasure 0 1).real (Set.Ioi u) =
      Real.exp (-(2 * u)) / 4
    rw [measureReal_Ioi_laplaceMeasure zero_lt_one hu.le]
    simp only [sub_zero, div_one]
    rw [div_mul_div_comm, ← Real.exp_add]
    ring_nf
  rw [hsurv, Real.log_div (Real.exp_pos _).ne' four_ne_zero, Real.log_exp]
  have h4 : Real.log 4 > 0 := Real.log_pos (by norm_num)
  have hden_ne : -(2 * u) - Real.log 4 ≠ 0 := by linarith
  field_simp [hu.ne', hden_ne]
  linarith

end ProbabilityTheory
