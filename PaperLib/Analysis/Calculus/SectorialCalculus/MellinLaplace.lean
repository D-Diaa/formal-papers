module

public import PaperLib.Analysis.SectorialCalculus.SemigroupLaplace

/-!
# Mellin–Laplace Pushforward Bridge on `(0, 1]`

Pushforward correspondence between the Mellin transform
$\mathcal{M}\mu(z) = \int_{(0, 1]} t^{z - 1}\,\mathrm{d}\mu(t)$ of a Borel measure on `(0, 1]`
and the unilateral Laplace transform on `[0, ∞)` under the negative-logarithm map
$\kappa(t) = -\log t$, together with basic algebraic, regularity, and boundedness properties,
the asymptotic limit $\lim_{x \to +\infty} \mathcal{M}\mu(x) = \mu(\{1\})$, and the change of
variables for multiplicative $C_0$-semigroup averages. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.kappaNegLog`: the negative-logarithm map $\kappa(t) = -\log t$
  sending `(0, 1]` to `[0, ∞)`.
- `PaperLib.MeasureTheory.mellinUnitInterval`: the unit-interval Mellin transform
  $\mathcal{M}\mu(z) = \int_{(0, 1]} t^{z - 1}\,\mathrm{d}\mu(t)$ for `μ : Measure ℝ` and
  `z : ℂ`.

## Main results

- `PaperLib.MeasureTheory.kappaNegLog_def`, `PaperLib.MeasureTheory.kappaNegLog_one`,
  `PaperLib.MeasureTheory.kappaNegLog_exp`, `PaperLib.MeasureTheory.exp_neg_kappaNegLog`,
  `PaperLib.MeasureTheory.kappaNegLog_mul`, `PaperLib.MeasureTheory.kappaNegLog_inv`,
  `PaperLib.MeasureTheory.kappaNegLog_rpow`, `PaperLib.MeasureTheory.measurable_kappaNegLog`,
  `PaperLib.MeasureTheory.continuousOn_kappaNegLog`,
  `PaperLib.MeasureTheory.strictAntiOn_kappaNegLog`,
  `PaperLib.MeasureTheory.antitoneOn_kappaNegLog`,
  `PaperLib.MeasureTheory.kappaNegLog_nonneg_of_mem_Ioc`: algebraic identities, regularity,
  monotonicity, and sign of `kappaNegLog`.
- `PaperLib.MeasureTheory.restrict_Ici_map_kappaNegLog`,
  `PaperLib.MeasureTheory.integrableOn_exp_map_kappaNegLog_iff`,
  `PaperLib.MeasureTheory.integrableOn_exp_map_kappaNegLog`: `[0, ∞)` support and exponential
  integrability equivalence for the pushforward measure $\kappa_*(\mu|_{(0, 1]})$.
- `PaperLib.MeasureTheory.mellinUnitInterval_def`,
  `PaperLib.MeasureTheory.mellinUnitInterval_zero_measure`,
  `PaperLib.MeasureTheory.mellinUnitInterval_one`,
  `PaperLib.MeasureTheory.mellinUnitInterval_dirac`,
  `PaperLib.MeasureTheory.mellinUnitInterval_smul`,
  `PaperLib.MeasureTheory.integrableOn_cpow_sub_one_of_one_le_re`,
  `PaperLib.MeasureTheory.mellinUnitInterval_add`,
  `PaperLib.MeasureTheory.norm_mellinUnitInterval_le`: evaluation, linearity, integrability, and
  half-plane bound for `mellinUnitInterval`.
- `PaperLib.MeasureTheory.mellinUnitInterval_eq_laplaceMeasure_map`,
  `PaperLib.MeasureTheory.tendsto_mellinUnitInterval_atTop`: pushforward identity
  $\mathcal{M}\mu(z) = \mathcal{L}(\kappa_* \mu|_{(0, 1]})(z - 1)$ and asymptotic limit
  $\lim_{x \to +\infty} \mathcal{M}\mu(x) = \mu(\{1\})$.
- `PaperLib.StronglyContinuousSemigroup.integral_Ioc_neg_log_eq_semigroupAverage`: change of
  variables between multiplicative `(0, 1]`-averages $\int_{(0, 1]} S(-\log t) x\,\mathrm{d}\mu(t)$
  and additive `[0, ∞)` strong semigroup averages $U_{\kappa_*(\mu|_{(0, 1]})} x$.

## References

* M. Haase, *The Functional Calculus for Sectorial Operators* (2006), Birkhäuser, Basel,
  Section 3.3, Proposition 3.3.2.
* E. Hille and R. S. Phillips, *Functional Analysis and Semi-Groups* (1957), American
  Mathematical Society Colloquium Publications **31**, American Mathematical Society, Providence,
  RI, Chapter XV.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 1
  and 8, ISBN 0-07-100276-6.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), McGraw-Hill, New York, Chapter 3 and Chapter
  13, ISBN 0-07-054236-8, Zbl 0867.46001.
* [V. I. Bogachev, *Measure Theory*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol. I, Chapter
  3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [D. V. Widder, *The Laplace Transform*][widder1941] (1941), Princeton Mathematical Series **6**,
  Princeton University Press, Chapters I–II.

## Tags

Mellin transform, Laplace transform, pushforward measure, semigroup average, dominated convergence
-/

public section

noncomputable section

open Filter Set Topology
open _root_.MeasureTheory
open TauCeti.Semigroups
open scoped NNReal

namespace PaperLib

/-! ### Negative-logarithm pushforward and unit-interval Mellin transform -/

namespace MeasureTheory

/-- The negative-logarithm map $\kappa(t) = -\log t$ sending `(0, 1]` to `[0, ∞)`. -/
@[expose]
def kappaNegLog (t : ℝ) : ℝ :=
  -Real.log t

/-- Unfolding lemma for `PaperLib.MeasureTheory.kappaNegLog`. -/
lemma kappaNegLog_def (t : ℝ) : kappaNegLog t = -Real.log t :=
  rfl

/-- Evaluation of `PaperLib.MeasureTheory.kappaNegLog` at `1`. -/
@[simp]
lemma kappaNegLog_one : kappaNegLog 1 = 0 := by
  simp [kappaNegLog_def]

/-- Composition of `PaperLib.MeasureTheory.kappaNegLog` with `Real.exp`. -/
@[simp]
lemma kappaNegLog_exp (u : ℝ) : kappaNegLog (Real.exp u) = -u := by
  simp [kappaNegLog_def]

/-- Exponential inversion of `PaperLib.MeasureTheory.kappaNegLog` on `(0, ∞)`. -/
@[simp]
lemma exp_neg_kappaNegLog {t : ℝ} (ht : 0 < t) : Real.exp (-kappaNegLog t) = t := by
  simp [kappaNegLog_def, Real.exp_log ht]

/-- Multiplicative-to-additive law for `PaperLib.MeasureTheory.kappaNegLog` on `ℝ \ {0}`. -/
lemma kappaNegLog_mul {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    kappaNegLog (s * t) = kappaNegLog s + kappaNegLog t := by
  simp only [kappaNegLog_def, Real.log_mul hs ht, neg_add]

/-- Inversion law for `PaperLib.MeasureTheory.kappaNegLog`. -/
@[simp]
lemma kappaNegLog_inv (t : ℝ) : kappaNegLog t⁻¹ = -kappaNegLog t := by
  simp [kappaNegLog_def]

/-- Real-power scaling law for `PaperLib.MeasureTheory.kappaNegLog` on `(0, ∞)`. -/
lemma kappaNegLog_rpow {t : ℝ} (ht : 0 < t) (r : ℝ) :
    kappaNegLog (t ^ r) = r * kappaNegLog t := by
  simp only [kappaNegLog_def, Real.log_rpow ht]
  ring

/-- Measurability of `PaperLib.MeasureTheory.kappaNegLog`. -/
@[fun_prop]
lemma measurable_kappaNegLog : Measurable kappaNegLog :=
  Real.measurable_log.neg

/-- Continuity of `PaperLib.MeasureTheory.kappaNegLog` on `(0, ∞)`. -/
@[fun_prop]
lemma continuousOn_kappaNegLog : ContinuousOn kappaNegLog (Ioi (0 : ℝ)) := by
  refine Real.continuousOn_log.neg.mono ?_
  intro t (ht : 0 < t)
  exact ht.ne'

/-- Strict antitonicity of `PaperLib.MeasureTheory.kappaNegLog` on `(0, ∞)`. -/
lemma strictAntiOn_kappaNegLog : StrictAntiOn kappaNegLog (Ioi (0 : ℝ)) :=
  fun _ hs _ ht hst ↦ neg_lt_neg (Real.strictMonoOn_log hs ht hst)

/-- Antitonicity of `PaperLib.MeasureTheory.kappaNegLog` on `(0, ∞)`. -/
lemma antitoneOn_kappaNegLog : AntitoneOn kappaNegLog (Ioi (0 : ℝ)) :=
  strictAntiOn_kappaNegLog.antitoneOn

/-- On `(0, 1]`, `PaperLib.MeasureTheory.kappaNegLog t` is nonnegative. -/
lemma kappaNegLog_nonneg_of_mem_Ioc {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    0 ≤ kappaNegLog t := by
  rw [kappaNegLog_def, neg_nonneg]
  exact Real.log_nonpos ht.1.le ht.2

/-- The Mellin transform $\mathcal{M}\mu(z) = \int_{(0, 1]} t^{z - 1}\,\mathrm{d}\mu(t)$. -/
@[expose]
def mellinUnitInterval (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) ∂μ

/-- Unfolding lemma for `PaperLib.MeasureTheory.mellinUnitInterval`. -/
lemma mellinUnitInterval_def (μ : Measure ℝ) (z : ℂ) :
    mellinUnitInterval μ z = ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) ∂μ :=
  rfl

/-- The unit-interval Mellin transform of the zero measure vanishes identically. -/
@[simp]
lemma mellinUnitInterval_zero_measure (z : ℂ) : mellinUnitInterval 0 z = 0 := by
  simp [mellinUnitInterval_def]

/-- Evaluation of `PaperLib.MeasureTheory.mellinUnitInterval` at `z = 1`. -/
@[simp]
lemma mellinUnitInterval_one (μ : Measure ℝ) :
    mellinUnitInterval μ 1 = ((μ.real (Ioc (0 : ℝ) 1) : ℝ) : ℂ) := by
  simp [mellinUnitInterval_def, Measure.real]

/-- Evaluation of `PaperLib.MeasureTheory.mellinUnitInterval` on a Dirac mass in `(0, 1]`. -/
lemma mellinUnitInterval_dirac {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1) (z : ℂ) :
    mellinUnitInterval (Measure.dirac t₀) z = (t₀ : ℂ) ^ (z - 1) := by
  simp [mellinUnitInterval_def, setIntegral_dirac, ht₀]

/-- Finite scalar scaling of a measure pulls out of `PaperLib.MeasureTheory.mellinUnitInterval`. -/
lemma mellinUnitInterval_smul (c : ℝ≥0) (μ : Measure ℝ) (z : ℂ) :
    mellinUnitInterval (c • μ) z = (c : ℂ) * mellinUnitInterval μ z := by
  rw [mellinUnitInterval_def, Measure.restrict_smul, ENNReal.smul_def, integral_smul_measure,
    ENNReal.coe_toReal, Complex.real_smul, mellinUnitInterval_def]

/-- The pushforward of `μ.restrict (Ioc 0 1)` under `kappaNegLog` is supported on `[0, ∞)`. -/
lemma restrict_Ici_map_kappaNegLog (μ : Measure ℝ) :
    (Measure.map kappaNegLog (μ.restrict (Ioc (0 : ℝ) 1))).restrict (Ici (0 : ℝ)) =
      Measure.map kappaNegLog (μ.restrict (Ioc (0 : ℝ) 1)) := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  change ∀ᵐ x : ℝ ∂Measure.map kappaNegLog (μ.restrict (Ioc (0 : ℝ) 1)), 0 ≤ x
  rw [ae_map_iff measurable_kappaNegLog.aemeasurable measurableSet_Ici]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ kappaNegLog_nonneg_of_mem_Ioc ht

/-- Pushforward equivalence of exponential integrability on `[0, ∞)` under
`Measure.map kappaNegLog (μ.restrict (Ioc 0 1))` and inverse-power integrability on `(0, 1]`. -/
lemma integrableOn_exp_map_kappaNegLog_iff (μ : Measure ℝ) (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (a * s)) (Ici (0 : ℝ))
        (Measure.map kappaNegLog (μ.restrict (Ioc (0 : ℝ) 1))) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-a)) (Ioc (0 : ℝ) 1) μ := by
  rw [IntegrableOn, restrict_Ici_map_kappaNegLog,
    integrable_map_measure (by fun_prop) measurable_kappaNegLog.aemeasurable]
  exact integrableOn_congr_fun (fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ by
    simp only [Function.comp_apply, kappaNegLog_def, Real.rpow_def_of_pos ht.1]
    congr 1
    ring) measurableSet_Ioc

/-- Pushforward integrability of `s ↦ Real.exp (a * s)` on `[0, ∞)` under
`Measure.map kappaNegLog (μ.restrict (Ioc 0 1))` from `IntegrableOn (· ^ (-a)) (Ioc 0 1) μ`. -/
lemma integrableOn_exp_map_kappaNegLog {μ : Measure ℝ} {a : ℝ}
    (hμ : IntegrableOn (fun t : ℝ ↦ t ^ (-a)) (Ioc (0 : ℝ) 1) μ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (a * s)) (Ici (0 : ℝ))
      (Measure.map kappaNegLog (μ.restrict (Ioc (0 : ℝ) 1))) :=
  (integrableOn_exp_map_kappaNegLog_iff μ a).mpr hμ

private lemma aestronglyMeasurable_cpow_sub_one (μ : Measure ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (μ.restrict (Ioc (0 : ℝ) 1)) :=
  (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
    fun _ (ht : _ ∈ Ioc (0 : ℝ) 1) ↦ Complex.mem_slitPlane_iff.mpr (Or.inl ht.1)
    ).aestronglyMeasurable measurableSet_Ioc

private lemma norm_cpow_sub_one_le_one {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖(t : ℂ) ^ (z - 1)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
  exact Real.rpow_le_one ht.1.le ht.2 (sub_nonneg.mpr hz)

/-- Integrability of `t ↦ (t : ℂ) ^ (z - 1)` on `(0, 1]` whenever `1 ≤ z.re` and
`μ (Ioc 0 1) < ∞`. -/
lemma integrableOn_cpow_sub_one_of_one_le_re (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) 1))] {z : ℂ} (hz : 1 ≤ z.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1)) (Ioc (0 : ℝ) 1) μ := by
  have hfin : μ (Ioc (0 : ℝ) 1) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict (Ioc (0 : ℝ) 1)) univ
  exact (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono'
    (aestronglyMeasurable_cpow_sub_one μ z)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ norm_cpow_sub_one_le_one ht hz)

/-- Additivity in the measure for `PaperLib.MeasureTheory.mellinUnitInterval` on `1 ≤ z.re`. -/
lemma mellinUnitInterval_add (μ ν : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) 1))]
    [IsFiniteMeasure (ν.restrict (Ioc (0 : ℝ) 1))] {z : ℂ} (hz : 1 ≤ z.re) :
    mellinUnitInterval (μ + ν) z = mellinUnitInterval μ z + mellinUnitInterval ν z := by
  simp only [mellinUnitInterval_def, Measure.restrict_add]
  exact integral_add_measure
    (integrableOn_cpow_sub_one_of_one_le_re μ hz)
    (integrableOn_cpow_sub_one_of_one_le_re ν hz)

/-- Half-plane bound `‖mellinUnitInterval μ z‖ ≤ μ.real (Ioc 0 1)` for `1 ≤ z.re`. -/
lemma norm_mellinUnitInterval_le (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) 1))] {z : ℂ} (hz : 1 ≤ z.re) :
    ‖mellinUnitInterval μ z‖ ≤ μ.real (Ioc (0 : ℝ) 1) := by
  rw [mellinUnitInterval_def]
  have hlt : μ (Ioc (0 : ℝ) 1) < ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_lt_top (μ.restrict (Ioc (0 : ℝ) 1)) univ
  exact (norm_setIntegral_le_of_norm_le_const hlt fun _ ht ↦
    norm_cpow_sub_one_le_one ht hz).trans_eq (one_mul _)

/-- **Mellin–Laplace pushforward identity**:
$\mathcal{M}\mu(z) = \mathcal{L}(\kappa_* \mu|_{(0,1]})(z - 1)$. -/
theorem mellinUnitInterval_eq_laplaceMeasure_map (μ : Measure ℝ) (z : ℂ) :
    mellinUnitInterval μ z =
      laplaceMeasure (Measure.map kappaNegLog (μ.restrict (Ioc (0 : ℝ) 1))) (z - 1) := by
  rw [mellinUnitInterval_def, laplaceMeasure_def, restrict_Ici_map_kappaNegLog,
    integral_map measurable_kappaNegLog.aemeasurable (by fun_prop)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'),
    ← Complex.ofReal_log ht.1.le, kappaNegLog_def]
  congr 1
  push_cast
  ring

/-- **Limit at $+\infty$ of $\mathcal{M}\mu$ on `(0, 1]`**:
$\lim_{x \to +\infty} \mathcal{M}\mu(x) = \mu(\{1\})$. -/
theorem tendsto_mellinUnitInterval_atTop (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) 1))] :
    Tendsto (fun x : ℝ ↦ mellinUnitInterval μ (x : ℂ)) atTop (𝓝 ((μ.real {1} : ℝ) : ℂ)) := by
  have hfin : μ (Ioc (0 : ℝ) 1) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (μ.restrict (Ioc (0 : ℝ) 1)) univ
  have hlim_int : Tendsto (fun x : ℝ ↦ ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ ((x : ℂ) - 1) ∂μ) atTop
      (𝓝 (∫ t in Ioc (0 : ℝ) 1, ({1} : Set ℝ).indicator (fun _ ↦ (1 : ℂ)) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun x ↦ aestronglyMeasurable_cpow_sub_one μ (x : ℂ))
      ?_ (integrableOn_const (hs := hfin)) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc (0 : ℝ) 1)
      exact norm_cpow_sub_one_le_one ht (by simpa using hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc (0 : ℝ) 1)
      by_cases ht1 : t = 1
      · subst ht1
        simp [indicator_of_mem]
      · rw [indicator_of_notMem ht1, tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun x : ℝ ↦ t ^ (x - 1)) atTop (𝓝 0) :=
          (tendsto_rpow_atTop_of_base_lt_one t (lt_trans (by norm_num) ht.1)
            (lt_of_le_of_ne ht.2 ht1)).comp (tendsto_id.atTop_add tendsto_const_nhds)
        exact h1.congr fun x ↦ by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.ofReal_re,
            Complex.one_re]
  have hsub : ({1} : Set ℝ) ⊆ Ioc (0 : ℝ) 1 := singleton_subset_iff.mpr ⟨zero_lt_one, le_rfl⟩
  simp_rw [mellinUnitInterval_def]
  rwa [setIntegral_indicator (measurableSet_singleton 1), inter_eq_right.mpr hsub,
    setIntegral_const, Complex.real_smul, mul_one] at hlim_int

end MeasureTheory

/-! ### Change of variables for multiplicative $C_0$-semigroup averages -/

namespace StronglyContinuousSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Change of variables between multiplicative `(0, 1]`-averages and additive `[0, ∞)`
semigroup averages**:
$\int_{(0, 1]} S(-\log t) x\,\mathrm{d}\mu(t) = U_{\kappa_* \mu|_{(0,1]}} x$. -/
theorem integral_Ioc_neg_log_eq_semigroupAverage
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {a M : ℝ}
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ M * Real.exp (a * t))
    {μ : Measure ℝ} (hμ : IntegrableOn (fun t : ℝ ↦ t ^ (-a)) (Ioc (0 : ℝ) 1) μ) (x : X) :
    ∃ hν : IntegrableOn (fun s : ℝ ↦ Real.exp (a * s)) (Ici (0 : ℝ))
        (Measure.map PaperLib.MeasureTheory.kappaNegLog (μ.restrict (Ioc (0 : ℝ) 1))),
      ∫ t in Ioc (0 : ℝ) 1, S.realOperator (-Real.log t) x ∂μ =
        S.semigroupAverage hS hbound hν x := by
  let hν := PaperLib.MeasureTheory.integrableOn_exp_map_kappaNegLog hμ
  refine ⟨hν, ?_⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.semigroupAverage_apply,
    PaperLib.MeasureTheory.restrict_Ici_map_kappaNegLog,
    integral_map PaperLib.MeasureTheory.measurable_kappaNegLog.aemeasurable
      (S.continuous_realOperator_apply x).aestronglyMeasurable]
  simp only [PaperLib.MeasureTheory.kappaNegLog_def]

end StronglyContinuousSemigroup

-- Non-vacuity check on `mellinUnitInterval` and `integral_Ioc_neg_log_eq_semigroupAverage` at an
-- interior point `e⁻¹ ∈ (0, 1]` for the identity semigroup on `ℂ`.
example :
    let t₀ : ℝ := Real.exp (-1)
    let S := TauCeti.Semigroups.StronglyContinuousSemigroup.id ℂ
    have hS : S.IsComplexLinear := S.isComplexLinear_iff.mpr fun t c x ↦ by simp [S]
    have hbd : ∀ t : ℝ, 0 ≤ t → ‖S.realOperator t‖ ≤ 1 * Real.exp (0 * t) :=
      fun t _ ↦ by simp [S, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    PaperLib.MeasureTheory.mellinUnitInterval (Measure.dirac t₀) 2 = (t₀ : ℂ) ∧
      ∃ hν : IntegrableOn (fun s : ℝ ↦ Real.exp (0 * s)) (Ici (0 : ℝ))
          (Measure.map PaperLib.MeasureTheory.kappaNegLog
            ((Measure.dirac t₀).restrict (Ioc (0 : ℝ) 1))),
        ∫ t in Ioc (0 : ℝ) 1, S.realOperator (-Real.log t) (1 : ℂ) ∂(Measure.dirac t₀) =
          S.semigroupAverage hS hbd hν 1 := by
  intro t₀ S hS hbd
  have ht₀ : t₀ ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos (-1), Real.exp_le_one_iff.mpr (by norm_num)⟩
  have hμ : IntegrableOn (fun t : ℝ ↦ t ^ (-(0 : ℝ))) (Ioc (0 : ℝ) 1) (Measure.dirac t₀) :=
    (integrable_dirac (by simp)).integrableOn
  refine ⟨?_, PaperLib.StronglyContinuousSemigroup.integral_Ioc_neg_log_eq_semigroupAverage
    S hS hbd hμ 1⟩
  rw [PaperLib.MeasureTheory.mellinUnitInterval_dirac ht₀]
  norm_num

end PaperLib

end
