module

public import PaperLib.Probability.Distributions.SmallBallMode.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Constant Approximating Sequence Optimality, Onsager–Machlup Functionals, and Gibbs Measures

This module introduces constant approximating sequence optimality (CASIO), Onsager–Machlup
functionals, the exhaustiveness condition Property `M(μ, E)`, and Gibbs (potential-reweighted)
probability measures on metric and measurable spaces.

## Main declarations

- `ProbabilityTheory.ConstantApproxSeqOptimal`: optimality of the constant approximating sequence
  with respect to small-ball mass ratios along every positive null sequence and approximating
  sequence.
- `ProbabilityTheory.IsOnsagerMachlup`: Onsager–Machlup functional `I` for a measure `μ` on a
  nonempty set `E`.
- `ProbabilityTheory.HasPropertyM`: vanishing of small-ball mass ratios of points outside `E`
  relative to points inside `E` as `r → 0⁺`.
- `ProbabilityTheory.IsExhaustiveOnsagerMachlup`: joint Onsager–Machlup functional and Property
  `M(μ, E)`.
- `ProbabilityTheory.potentialMeasure`: Gibbs probability measure obtained by reweighting a base
  measure `μ₀` by `exp (-Φ)` and normalizing by the partition function.
-/

open Filter MeasureTheory Metric Topology
open scoped ENNReal

namespace ProbabilityTheory

public section

section CASIO

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Constant approximating sequence optimality (CASIO) of `u` for a measure `μ`: for every positive
null sequence `(rₙ)` and every approximating sequence `uₙ → u`, the small-ball mass ratio satisfies
`1 ≤ liminf_{n → ∞} μ(B_{rₙ}(u)) / μ(B_{rₙ}(uₙ))`. -/
def ConstantApproxSeqOptimal (μ : Measure X) (u : X) : Prop :=
  ∀ r : ℕ → ℝ, IsNullSeq r → ∀ uSeq : ℕ → X, IsApproxSeq u uSeq →
    1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ u (uSeq n) (r n)) Filter.atTop

/-- Definitional unfolding of `ProbabilityTheory.ConstantApproxSeqOptimal`. -/
theorem constantApproxSeqOptimal_def (μ : Measure X) (u : X) :
    ConstantApproxSeqOptimal μ u ↔
      ∀ r : ℕ → ℝ, IsNullSeq r → ∀ uSeq : ℕ → X, IsApproxSeq u uSeq →
        1 ≤ Filter.liminf (fun n ↦ ballMassRatio μ u (uSeq n) (r n)) Filter.atTop :=
  Iff.rfl

/-- Scaling a measure by a positive finite constant preserves `ConstantApproxSeqOptimal`. -/
theorem constantApproxSeqOptimal_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (u : X) :
    ConstantApproxSeqOptimal (c • μ) u ↔ ConstantApproxSeqOptimal μ u := by
  simp only [constantApproxSeqOptimal_def, ballMassRatio_smul hc0 hctop]

/-- Every Dirac point mass `δ_x` satisfies `ConstantApproxSeqOptimal` at its atom `x`. -/
theorem constantApproxSeqOptimal_dirac_self (x : X) :
    ConstantApproxSeqOptimal (Measure.dirac x) x := by
  rw [constantApproxSeqOptimal_def]
  intro r hr uSeq _
  refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  rw [one_le_ballMassRatio_iff]
  have hx_mem : x ∈ Metric.ball x (r n) := Metric.mem_ball_self (hr.pos n)
  have hle_univ : Measure.dirac x (Metric.ball (uSeq n) (r n)) ≤ 1 := by
    calc
      Measure.dirac x (Metric.ball (uSeq n) (r n)) ≤ Measure.dirac x Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hone_le : 1 ≤ Measure.dirac x (Metric.ball x (r n)) := by
    rw [Measure.dirac_apply_of_mem hx_mem]
  exact hle_univ.trans hone_le

end CASIO

section OnsagerMachlup

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- `I : X → ℝ` is an Onsager–Machlup functional for `μ` on a nonempty set `E` if for all
`u, v ∈ E`, `ballMassRatio μ u v r → exp (I v - I u)` in `ℝ≥0∞` as `r → 0⁺`. -/
def IsOnsagerMachlup (μ : Measure X) (E : Set X) (I : X → ℝ) : Prop :=
  E.Nonempty ∧ ∀ u ∈ E, ∀ v ∈ E,
    Filter.Tendsto (fun r : ℝ ↦ ballMassRatio μ u v r) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (Real.exp (I v - I u))))

/-- Definitional unfolding of `ProbabilityTheory.IsOnsagerMachlup`. -/
theorem isOnsagerMachlup_def (μ : Measure X) (E : Set X) (I : X → ℝ) :
    IsOnsagerMachlup μ E I ↔
      E.Nonempty ∧ ∀ u ∈ E, ∀ v ∈ E,
        Filter.Tendsto (fun r : ℝ ↦ ballMassRatio μ u v r) (𝓝[>] (0 : ℝ))
          (𝓝 (ENNReal.ofReal (Real.exp (I v - I u)))) :=
  Iff.rfl

/-- The domain of an Onsager–Machlup functional is nonempty. -/
theorem IsOnsagerMachlup.nonempty {μ : Measure X} {E : Set X} {I : X → ℝ}
    (h : IsOnsagerMachlup μ E I) : E.Nonempty :=
  h.1

/-- Right-hand limit of small-ball mass ratios for an Onsager–Machlup functional. -/
theorem IsOnsagerMachlup.tendsto_ballMassRatio {μ : Measure X} {E : Set X} {I : X → ℝ}
    (h : IsOnsagerMachlup μ E I) {u v : X} (hu : u ∈ E) (hv : v ∈ E) :
    Filter.Tendsto (fun r : ℝ ↦ ballMassRatio μ u v r) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (Real.exp (I v - I u)))) :=
  h.2 u hu v hv

/-- Sequential limit of small-ball mass ratios along any positive null sequence for an
Onsager–Machlup functional. -/
theorem IsOnsagerMachlup.tendsto_isNullSeq {μ : Measure X} {E : Set X} {I : X → ℝ}
    (h : IsOnsagerMachlup μ E I) {u v : X} (hu : u ∈ E) (hv : v ∈ E) {r : ℕ → ℝ}
    (hr : IsNullSeq r) :
    Filter.Tendsto (fun n ↦ ballMassRatio μ u v (r n)) Filter.atTop
      (𝓝 (ENNReal.ofReal (Real.exp (I v - I u)))) :=
  (h.tendsto_ballMassRatio hu hv).comp hr.tendsto_nhdsWithin_Ioi

/-- Adding a real constant to an Onsager–Machlup functional yields another Onsager–Machlup
functional on the same domain. -/
theorem IsOnsagerMachlup.add_const {μ : Measure X} {E : Set X} {I : X → ℝ}
    (h : IsOnsagerMachlup μ E I) (c : ℝ) :
    IsOnsagerMachlup μ E (fun x ↦ I x + c) := by
  refine ⟨h.nonempty, fun u hu v hv ↦ ?_⟩
  have hsub : I v + c - (I u + c) = I v - I u := by ring
  rw [hsub]
  exact h.tendsto_ballMassRatio hu hv

/-- Scaling a measure by a positive finite constant preserves `IsOnsagerMachlup`. -/
theorem isOnsagerMachlup_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (E : Set X) (I : X → ℝ) :
    IsOnsagerMachlup (c • μ) E I ↔ IsOnsagerMachlup μ E I := by
  simp only [isOnsagerMachlup_def, ballMassRatio_smul hc0 hctop]

/-- Property `M(μ, E)`: for every `u ∈ E` and `v ∉ E`, the small-ball mass ratio
`μ(B_r(v)) / μ(B_r(u))` vanishes as `r → 0⁺`. -/
def HasPropertyM (μ : Measure X) (E : Set X) : Prop :=
  ∀ u ∈ E, ∀ v, v ∉ E →
    Filter.Tendsto (fun r : ℝ ↦ ballMassRatio μ v u r) (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.HasPropertyM`. -/
theorem hasPropertyM_def (μ : Measure X) (E : Set X) :
    HasPropertyM μ E ↔
      ∀ u ∈ E, ∀ v, v ∉ E →
        Filter.Tendsto (fun r : ℝ ↦ ballMassRatio μ v u r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  Iff.rfl

/-- Sequential limit along any positive null sequence under Property `M(μ, E)`. -/
theorem HasPropertyM.tendsto_isNullSeq {μ : Measure X} {E : Set X} (h : HasPropertyM μ E)
    {u v : X} (hu : u ∈ E) (hv : v ∉ E) {r : ℕ → ℝ} (hr : IsNullSeq r) :
    Filter.Tendsto (fun n ↦ ballMassRatio μ v u (r n)) Filter.atTop (𝓝 0) :=
  (h u hu v hv).comp hr.tendsto_nhdsWithin_Ioi

/-- Scaling a measure by a positive finite constant preserves `HasPropertyM`. -/
theorem hasPropertyM_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (E : Set X) :
    HasPropertyM (c • μ) E ↔ HasPropertyM μ E := by
  simp only [hasPropertyM_def, ballMassRatio_smul hc0 hctop]

/-- An exhaustive Onsager–Machlup functional for `μ` on `E` is an Onsager–Machlup functional
satisfying Property `M(μ, E)`. -/
def IsExhaustiveOnsagerMachlup (μ : Measure X) (E : Set X) (I : X → ℝ) : Prop :=
  IsOnsagerMachlup μ E I ∧ HasPropertyM μ E

/-- Definitional unfolding of `ProbabilityTheory.IsExhaustiveOnsagerMachlup`. -/
theorem isExhaustiveOnsagerMachlup_def (μ : Measure X) (E : Set X) (I : X → ℝ) :
    IsExhaustiveOnsagerMachlup μ E I ↔ IsOnsagerMachlup μ E I ∧ HasPropertyM μ E :=
  Iff.rfl

/-- Adding a real constant preserves exhaustiveness of an Onsager–Machlup functional. -/
theorem IsExhaustiveOnsagerMachlup.add_const {μ : Measure X} {E : Set X} {I : X → ℝ}
    (h : IsExhaustiveOnsagerMachlup μ E I) (c : ℝ) :
    IsExhaustiveOnsagerMachlup μ E (fun x ↦ I x + c) :=
  ⟨h.1.add_const c, h.2⟩

/-- Scaling a measure by a positive finite constant preserves `IsExhaustiveOnsagerMachlup`. -/
theorem isExhaustiveOnsagerMachlup_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (E : Set X) (I : X → ℝ) :
    IsExhaustiveOnsagerMachlup (c • μ) E I ↔ IsExhaustiveOnsagerMachlup μ E I := by
  simp only [isExhaustiveOnsagerMachlup_def, isOnsagerMachlup_smul hc0 hctop,
    hasPropertyM_smul hc0 hctop]

/-- For any point `x` in a metric space with open measurable sets, the zero functional on `{x}` is
an exhaustive Onsager–Machlup functional for the Dirac measure `δ_x`. -/
theorem isExhaustiveOnsagerMachlup_dirac [OpensMeasurableSpace X] (x : X) :
    IsExhaustiveOnsagerMachlup (Measure.dirac x) {x} (fun _ ↦ 0) := by
  refine ⟨⟨Set.singleton_nonempty x, ?_⟩, ?_⟩
  · intro u hu v hv
    simp only [Set.mem_singleton_iff] at hu hv
    rw [hu, hv]
    have hconst : (fun r : ℝ ↦ ballMassRatio (Measure.dirac x) x x r) = fun _ ↦ 1 := by
      ext r
      exact ballMassRatio_self (Measure.dirac x) x r
    rw [hconst, sub_self, Real.exp_zero, ENNReal.ofReal_one]
    exact tendsto_const_nhds
  · intro u hu v hv
    simp only [Set.mem_singleton_iff] at hu hv
    rw [hu]
    have hdist : 0 < dist v x := dist_pos.mpr hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hdist] with r hr
    have hx_ball : Measure.dirac x (Metric.ball x r) = 1 := by
      rw [Measure.dirac_apply' x Metric.isOpen_ball.measurableSet,
        Set.indicator_of_mem (Metric.mem_ball_self hr.1), Pi.one_apply]
    have hv_ball : Measure.dirac x (Metric.ball v r) = 0 := by
      have hnot : x ∉ Metric.ball v r := by
        rw [Metric.mem_ball, dist_comm]
        exact not_lt.mpr hr.2.le
      rw [Measure.dirac_apply' x Metric.isOpen_ball.measurableSet, Set.indicator_of_notMem hnot]
    exact (ballMassRatio_eq_zero_of_zero_pos hv_ball (by simp [hx_ball])).symm

end OnsagerMachlup

section PotentialMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The Gibbs (potential-reweighted) probability measure obtained by weighting `μ₀` with the
Boltzmann factor `exp (-Φ)` and normalizing by the partition function
`Z = ∫ exp (-Φ(x)) dμ₀(x)`. -/
noncomputable def potentialMeasure (μ₀ : Measure X) (Φ : X → ℝ) : Measure X :=
  (∫⁻ x, ENNReal.ofReal (Real.exp (-Φ x)) ∂μ₀)⁻¹ •
    μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x)))

/-- Definitional unfolding of `ProbabilityTheory.potentialMeasure`. -/
theorem potentialMeasure_def (μ₀ : Measure X) (Φ : X → ℝ) :
    potentialMeasure μ₀ Φ =
      (∫⁻ x, ENNReal.ofReal (Real.exp (-Φ x)) ∂μ₀)⁻¹ •
        μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) := by
  rw [potentialMeasure]

/-- For any nonzero measure `μ₀` and measurable potential `Φ`, the Boltzmann partition function
`∫⁻ x, exp (-Φ x) ∂μ₀` is strictly positive. -/
theorem lintegral_exp_neg_pos {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0) {Φ : X → ℝ} (hΦ : Measurable Φ) :
    0 < ∫⁻ x, ENNReal.ofReal (Real.exp (-Φ x)) ∂μ₀ := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hΦ.neg)
  refine pos_iff_ne_zero.mpr fun hzero ↦ hμ₀ ?_
  have hae : (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) =ᵐ[μ₀] 0 :=
    (lintegral_eq_zero_iff hmeas).mp hzero
  have huniv : μ₀ Set.univ = 0 := by
    have hsub : Set.univ ⊆ {x | ENNReal.ofReal (Real.exp (-Φ x)) ≠ 0} := fun x _ ↦
      (ENNReal.ofReal_pos.mpr (Real.exp_pos (-Φ x))).ne'
    exact measure_mono_null hsub hae
  exact Measure.measure_univ_eq_zero.mp huniv

/-- If `μ₀` is a nonzero measure and `Φ` is a measurable potential with finite partition function,
then `potentialMeasure μ₀ Φ` is a probability measure. -/
theorem isProbabilityMeasure_potentialMeasure {μ₀ : Measure X} [NeZero μ₀]
    {Φ : X → ℝ} (hΦ : Measurable Φ)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-Φ x)) ∂μ₀ ≠ ⊤) :
    IsProbabilityMeasure (potentialMeasure μ₀ Φ) := by
  refine ⟨?_⟩
  rw [potentialMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (lintegral_exp_neg_pos (NeZero.ne μ₀) hΦ).ne' hZ

/-- Variant of `isProbabilityMeasure_potentialMeasure` taking an explicit proof `μ₀ ≠ 0`. -/
theorem isProbabilityMeasure_potentialMeasure_of_ne_zero {μ₀ : Measure X} (hμ₀ : μ₀ ≠ 0)
    {Φ : X → ℝ} (hΦ : Measurable Φ)
    (hZ : ∫⁻ x, ENNReal.ofReal (Real.exp (-Φ x)) ∂μ₀ ≠ ⊤) :
    IsProbabilityMeasure (potentialMeasure μ₀ Φ) :=
  have : NeZero μ₀ := ⟨hμ₀⟩
  isProbabilityMeasure_potentialMeasure hΦ hZ

/-- Evaluation of `potentialMeasure μ₀ Φ` on a measurable set `s`. -/
@[simp]
theorem potentialMeasure_apply (μ₀ : Measure X) (Φ : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    potentialMeasure μ₀ Φ s =
      (∫⁻ x, ENNReal.ofReal (Real.exp (-Φ x)) ∂μ₀)⁻¹ *
        ∫⁻ x in s, ENNReal.ofReal (Real.exp (-Φ x)) ∂μ₀ := by
  rw [potentialMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs]

/-- Reweighting a probability measure by the zero potential leaves it unchanged. -/
theorem potentialMeasure_zero_potential (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    potentialMeasure μ₀ (fun _ ↦ 0) = μ₀ := by
  ext s hs
  rw [potentialMeasure_apply μ₀ (fun _ ↦ 0) hs]
  simp [measure_univ]

end PotentialMeasure

end

end ProbabilityTheory
