module

public import Mathlib.Probability.IdentDistrib

/-!
# Single-Hop Renewal AoI Threshold Optimization

Reusable renewal-theoretic optimization infrastructure for single-hop Age of Information (AoI)
minimization over causal inter-generation policies, proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.renewalAoIRatio`: the renewal-reward AoI quotient
  $\mathbb{E}[U^2] / (2\,\mathbb{E}[U])$.
- `PaperLib.ProbabilityTheory.renewalThresholdExcessSq`: the threshold excess-squared functional
  $\mathbb{E}[\max(Y - \beta, 0)^2] - \beta^2$.
- `PaperLib.ProbabilityTheory.renewalAoIThreshold`: the canonical positive threshold $\beta^* > 0$
  solving $\mathbb{E}[\max(Y, \beta)] = \mathbb{E}[\max(Y, \beta)^2] / (2\beta)$.

## Main results

- Definitional, scaling, congruence, and distributional invariance properties:
  `PaperLib.ProbabilityTheory.renewalAoIRatio_def`,
  `PaperLib.ProbabilityTheory.renewalAoIRatio_zero_measure`,
  `PaperLib.ProbabilityTheory.renewalAoIRatio_const`,
  `PaperLib.ProbabilityTheory.renewalAoIRatio_const_mul`,
  `PaperLib.ProbabilityTheory.renewalAoIRatio_congr_ae`,
  `PaperLib.ProbabilityTheory.IdentDistrib.renewalAoIRatio_eq`,
  `PaperLib.ProbabilityTheory.renewalThresholdExcessSq_def`,
  `PaperLib.ProbabilityTheory.renewalThresholdExcessSq_zero`,
  `PaperLib.ProbabilityTheory.renewalThresholdExcessSq_zero_measure`,
  `PaperLib.ProbabilityTheory.renewalThresholdExcessSq_zero_of_nonneg`,
  `PaperLib.ProbabilityTheory.renewalThresholdExcessSq_congr_ae`,
  `PaperLib.ProbabilityTheory.renewalAoIThreshold_def`, and
  `PaperLib.ProbabilityTheory.renewalAoIThreshold_congr_ae`.
- Pointwise algebraic identities and inequalities
  (`PaperLib.ProbabilityTheory.max_sq_sub_two_mul_eq`,
  `PaperLib.ProbabilityTheory.max_sq_sub_two_mul_le`) and integrability
  (`PaperLib.ProbabilityTheory.integrable_max_const`,
  `PaperLib.ProbabilityTheory.integrable_max_const_sq`,
  `PaperLib.ProbabilityTheory.integrable_max_sub_sq`).
- Continuity and strict antitonicity on $[0, \infty)$
  (`PaperLib.ProbabilityTheory.continuousOn_renewalThresholdExcessSq`,
  `PaperLib.ProbabilityTheory.strictAntiOn_renewalThresholdExcessSq`).
- Existence, uniqueness, and fixed-point characterizations of the optimal threshold
  (`PaperLib.ProbabilityTheory.renewalThresholdExcessSq_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.existsUnique_pos_renewalAoIThreshold`,
  `PaperLib.ProbabilityTheory.renewalAoIThreshold_pos`,
  `PaperLib.ProbabilityTheory.integral_max_renewalAoIThreshold_eq`,
  `PaperLib.ProbabilityTheory.eq_renewalAoIThreshold_of_eq`,
  `PaperLib.ProbabilityTheory.renewalAoIRatio_max_threshold_eq`).
- Single-cycle and Cesàro renewal lower bounds
  (`PaperLib.ProbabilityTheory.renewalAoIThreshold_le_renewalAoIRatio`,
  `PaperLib.ProbabilityTheory.renewalAoIThreshold_le_liminf_cesaro`,
  `PaperLib.ProbabilityTheory.renewalAoIThreshold_le_liminf_cesaro_of_isBoundedUnder`,
  `PaperLib.ProbabilityTheory.coe_renewalAoIThreshold_le_liminf_cesaro`), together with the
  deterministic constant-service evaluation
  (`PaperLib.ProbabilityTheory.renewalAoIThreshold_const`) and an unbounded-ratio sharpness
  witness (`PaperLib.ProbabilityTheory.renewalAoIThreshold_gt_liminf_unbounded`).

## References

- R. D. Yates, Y. Sun, D. R. Brown, S. K. Kaul, E. Modiano, and S. Ulukus, "Age of Information:
  An Introduction and Survey", *IEEE J. Sel. Areas Commun.* (2021),
  `doi:10.1109/jsac.2021.3065072`.
- M. Costa, M. Codreanu, and A. Ephremides, "On the Age of Information in Status Update Systems
  With Packet Management", *IEEE Trans. Inf. Theory* (2016), `doi:10.1109/tit.2016.2533395`.
- M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomized Algorithms and
  Probabilistic Analysis*, Cambridge University Press (2005), `doi:10.1017/cbo9780511813603`.
- O. Kallenberg, *Foundations of Modern Probability*, Springer (2021),
  `doi:10.1007/978-3-030-61871-1`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The single-hop renewal Age-of-Information (AoI) ratio
$\mathbb{E}[U^2] / (2\,\mathbb{E}[U])$ for a cycle-length random variable `U` under `μ`. -/
@[expose]
noncomputable def renewalAoIRatio (μ : Measure Ω) (U : Ω → ℝ) : ℝ :=
  (∫ ω, (U ω) ^ 2 ∂μ) / (2 * ∫ ω, U ω ∂μ)

/-- Definitional equation for `renewalAoIRatio`. -/
theorem renewalAoIRatio_def (μ : Measure Ω) (U : Ω → ℝ) :
    renewalAoIRatio μ U = (∫ ω, (U ω) ^ 2 ∂μ) / (2 * ∫ ω, U ω ∂μ) := rfl

/-- The threshold excess-squared functional $\mathbb{E}[\max(Y - \beta, 0)^2] - \beta^2$
under measure `μ`. -/
@[expose]
noncomputable def renewalThresholdExcessSq (μ : Measure Ω) (Y : Ω → ℝ) (β : ℝ) : ℝ :=
  (∫ ω, (max (Y ω - β) 0) ^ 2 ∂μ) - β ^ 2

/-- Definitional equation for `renewalThresholdExcessSq`. -/
theorem renewalThresholdExcessSq_def (μ : Measure Ω) (Y : Ω → ℝ) (β : ℝ) :
    renewalThresholdExcessSq μ Y β = (∫ ω, (max (Y ω - β) 0) ^ 2 ∂μ) - β ^ 2 := rfl

/-- The optimal single-hop renewal AoI threshold $\beta^* > 0$, chosen as the unique positive
solution to $\mathbb{E}[\max(Y, \beta)] = \mathbb{E}[\max(Y, \beta)^2] / (2\beta)$ when it
exists. -/
@[expose]
noncomputable def renewalAoIThreshold (μ : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  Classical.epsilon (fun β : ℝ ↦
    0 < β ∧ ∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β))

/-- Definitional equation for `renewalAoIThreshold`. -/
theorem renewalAoIThreshold_def (μ : Measure Ω) (Y : Ω → ℝ) :
    renewalAoIThreshold μ Y = Classical.epsilon (fun β : ℝ ↦
      0 < β ∧ ∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β)) := rfl

@[simp]
theorem renewalAoIRatio_zero_measure (U : Ω → ℝ) :
    renewalAoIRatio (0 : Measure Ω) U = 0 := by
  simp [renewalAoIRatio]

@[simp]
theorem renewalAoIRatio_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    renewalAoIRatio μ (fun _ ↦ c) = c / 2 := by
  rw [renewalAoIRatio_def]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
  field_simp

@[simp]
theorem renewalAoIRatio_const_mul (μ : Measure Ω) (c : ℝ) (U : Ω → ℝ) :
    renewalAoIRatio μ (fun ω ↦ c * U ω) = c * renewalAoIRatio μ U := by
  rw [renewalAoIRatio_def, renewalAoIRatio_def]
  have h1 : (∫ ω, (c * U ω) ^ 2 ∂μ) = c ^ 2 * ∫ ω, (U ω) ^ 2 ∂μ := by
    simp_rw [mul_pow, integral_const_mul]
  have h2 : (∫ ω, c * U ω ∂μ) = c * ∫ ω, U ω ∂μ := integral_const_mul c U
  rw [h1, h2]
  field_simp

/-- Congruence of `renewalAoIRatio` under `μ`-a.e. equality. -/
theorem renewalAoIRatio_congr_ae {μ : Measure Ω} {U V : Ω → ℝ} (h : U =ᵐ[μ] V) :
    renewalAoIRatio μ U = renewalAoIRatio μ V := by
  have h1 : (∫ ω, (U ω) ^ 2 ∂μ) = ∫ ω, (V ω) ^ 2 ∂μ :=
    integral_congr_ae (h.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [renewalAoIRatio_def, renewalAoIRatio_def, h1, integral_congr_ae h]

/-- Distributional invariance of `renewalAoIRatio`. -/
theorem IdentDistrib.renewalAoIRatio_eq
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {U : Ω → ℝ} {V : Ω' → ℝ} (h : IdentDistrib U V μ ν) :
    renewalAoIRatio μ U = renewalAoIRatio ν V := by
  rw [renewalAoIRatio_def, renewalAoIRatio_def, h.integral_eq]
  congr 2
  exact (h.comp (measurable_id.pow_const 2)).integral_eq

@[simp]
theorem renewalThresholdExcessSq_zero (μ : Measure Ω) (Y : Ω → ℝ) :
    renewalThresholdExcessSq μ Y 0 = ∫ ω, (max (Y ω) 0) ^ 2 ∂μ := by
  simp [renewalThresholdExcessSq]

@[simp]
theorem renewalThresholdExcessSq_zero_measure (Y : Ω → ℝ) (β : ℝ) :
    renewalThresholdExcessSq (0 : Measure Ω) Y β = -β ^ 2 := by
  simp [renewalThresholdExcessSq]

/-- Under `0 ≤ᵐ[μ] Y`, `renewalThresholdExcessSq μ Y 0` equals the second moment
$\int Y^2 \, d\mu$. -/
theorem renewalThresholdExcessSq_zero_of_nonneg {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : 0 ≤ᵐ[μ] Y) :
    renewalThresholdExcessSq μ Y 0 = ∫ ω, (Y ω) ^ 2 ∂μ := by
  rw [renewalThresholdExcessSq_zero]
  refine integral_congr_ae (hY.mono fun ω hω ↦ ?_)
  dsimp only [Pi.zero_apply] at hω
  dsimp only
  rw [max_eq_left hω]

/-- Congruence of `renewalThresholdExcessSq` under `μ`-a.e. equality. -/
theorem renewalThresholdExcessSq_congr_ae {μ : Measure Ω} {Y Z : Ω → ℝ}
    (h : Y =ᵐ[μ] Z) (β : ℝ) :
    renewalThresholdExcessSq μ Y β = renewalThresholdExcessSq μ Z β := by
  rw [renewalThresholdExcessSq_def, renewalThresholdExcessSq_def]
  congr 1
  exact integral_congr_ae (h.mono fun ω hω ↦ by dsimp only; rw [hω])

/-- Congruence of `renewalAoIThreshold` under `μ`-a.e. equality. -/
theorem renewalAoIThreshold_congr_ae {μ : Measure Ω} {Y Z : Ω → ℝ} (h : Y =ᵐ[μ] Z) :
    renewalAoIThreshold μ Y = renewalAoIThreshold μ Z := by
  simp only [renewalAoIThreshold_def]
  congr 1
  ext β
  have h1 : (∫ ω, max (Y ω) β ∂μ) = ∫ ω, max (Z ω) β ∂μ :=
    integral_congr_ae (h.mono fun ω hω ↦ by dsimp only; rw [hω])
  have h2 : (∫ ω, (max (Y ω) β) ^ 2 ∂μ) = ∫ ω, (max (Z ω) β) ^ 2 ∂μ :=
    integral_congr_ae (h.mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [h1, h2]

end Definitions

section Pointwise

/-- Pointwise algebraic identity relating `(max y β) ^ 2 - 2 * β * max y β` to
`(max (y - β) 0) ^ 2 - β ^ 2`. -/
theorem max_sq_sub_two_mul_eq (β y : ℝ) :
    (max y β) ^ 2 - 2 * β * max y β = (max (y - β) 0) ^ 2 - β ^ 2 := by
  rcases le_total y β with h | h
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Pointwise quadratic lower bound `(max y β) ^ 2 - 2 * β * max y β ≤ u ^ 2 - 2 * β * u`
whenever `y ≤ u`. -/
theorem max_sq_sub_two_mul_le (β y u : ℝ) (hyu : y ≤ u) :
    (max y β) ^ 2 - 2 * β * max y β ≤ u ^ 2 - 2 * β * u := by
  rcases le_total y β with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (u - β)]
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hyu) (sub_nonneg.mpr h)]

private lemma abs_max_sub_sq_sub_max_sub_sq_le {y β₁ β₂ : ℝ}
    (hy : 0 ≤ y) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    |(max (y - β₁) 0) ^ 2 - (max (y - β₂) 0) ^ 2| ≤ 2 * y * |β₁ - β₂| := by
  have h_eq : (max (y - β₁) 0) ^ 2 - (max (y - β₂) 0) ^ 2 =
      (max (y - β₁) 0 + max (y - β₂) 0) * (max (y - β₁) 0 - max (y - β₂) 0) := by
    ring
  rw [h_eq, abs_mul]
  have h1 : 0 ≤ max (y - β₁) 0 := le_max_right _ _
  have h2 : max (y - β₁) 0 ≤ y := max_le (sub_le_self y hβ₁) hy
  have h3 : 0 ≤ max (y - β₂) 0 := le_max_right _ _
  have h4 : max (y - β₂) 0 ≤ y := max_le (sub_le_self y hβ₂) hy
  have h_sum : |max (y - β₁) 0 + max (y - β₂) 0| ≤ 2 * y := by
    rw [abs_of_nonneg (add_nonneg h1 h3)]
    linarith
  have h_diff : |max (y - β₁) 0 - max (y - β₂) 0| ≤ |β₁ - β₂| := by
    rw [abs_sub_le_iff]
    constructor
    · have h_sub : y - β₁ ≤ (y - β₂) + |β₁ - β₂| := by
        have h_abs : β₂ - β₁ ≤ |β₁ - β₂| := by
          rw [abs_sub_comm]
          exact le_abs_self (β₂ - β₁)
        linarith
      have h_le : max (y - β₁) 0 ≤ max (y - β₂) 0 + |β₁ - β₂| :=
        max_le (h_sub.trans (add_le_add_left (le_max_left _ _) _))
          (by linarith [le_max_right (y - β₂) 0, abs_nonneg (β₁ - β₂)])
      linarith
    · have h_sub : y - β₂ ≤ (y - β₁) + |β₁ - β₂| := by
        linarith [le_abs_self (β₁ - β₂)]
      have h_le : max (y - β₂) 0 ≤ max (y - β₁) 0 + |β₁ - β₂| :=
        max_le (h_sub.trans (add_le_add_left (le_max_left _ _) _))
          (by linarith [le_max_right (y - β₁) 0, abs_nonneg (β₁ - β₂)])
      linarith
  exact mul_le_mul h_sum h_diff (abs_nonneg _) (by linarith)

end Pointwise

section IntegrabilityAndMonotonicity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}

private lemma integrable_of_nonneg_of_sq (hY0 : 0 ≤ᵐ[μ] Y)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) :
    Integrable Y μ := by
  have h_ae : (fun ω ↦ Real.sqrt ((Y ω) ^ 2)) =ᵐ[μ] Y :=
    hY0.mono fun ω hω ↦ Real.sqrt_sq hω
  have h_meas : AEStronglyMeasurable Y μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hY2.aestronglyMeasurable).congr h_ae
  refine ((integrable_const 1).add hY2).mono' h_meas (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|Y ω| - 1), sq_abs (Y ω)]

/-- Integrability of `fun ω ↦ max (Y ω) β` on a finite measure space. -/
theorem integrable_max_const (hY : Integrable Y μ) (β : ℝ) :
    Integrable (fun ω ↦ max (Y ω) β) μ :=
  hY.sup (integrable_const β)

/-- Integrability of `fun ω ↦ (max (Y ω) β) ^ 2` on a finite measure space when `Y` and `Y ^ 2`
are integrable. -/
theorem integrable_max_const_sq (hY : Integrable Y μ)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) (β : ℝ) :
    Integrable (fun ω ↦ (max (Y ω) β) ^ 2) μ := by
  refine (hY2.add (integrable_const (β ^ 2))).mono'
    ((hY.aestronglyMeasurable.sup aestronglyMeasurable_const).pow 2)
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total (Y ω) β with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg (Y ω)]
  · rw [max_eq_left h]
    linarith [sq_nonneg β]

/-- Integrability of `fun ω ↦ (max (Y ω - β) 0) ^ 2` on a finite measure space when `Y` and
`Y ^ 2` are integrable. -/
theorem integrable_max_sub_sq (hY : Integrable Y μ)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) (β : ℝ) :
    Integrable (fun ω ↦ (max (Y ω - β) 0) ^ 2) μ := by
  refine ((hY2.const_mul 2).add (integrable_const (2 * β ^ 2))).mono'
    (((hY.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const).pow 2)
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total (Y ω - β) 0 with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (Y ω), sq_nonneg β]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (Y ω + β)]

/-- Continuity of `renewalThresholdExcessSq μ Y` on `[0, ∞)` via global Lipschitz continuity
of its integral term. -/
theorem continuousOn_renewalThresholdExcessSq (hY0 : 0 ≤ᵐ[μ] Y)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) :
    ContinuousOn (renewalThresholdExcessSq μ Y) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun β ↦ ∫ ω, (max (Y ω - β) 0) ^ 2 ∂μ
  have hK_nonneg : 0 ≤ 2 * ∫ ω, Y ω ∂μ :=
    mul_nonneg zero_le_two (integral_nonneg_of_ae hY0)
  let K : ℝ≥0 := ⟨2 * ∫ ω, Y ω ∂μ, hK_nonneg⟩
  have h_lip : LipschitzOnWith K g (Set.Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro β₁ hβ₁ β₂ hβ₂
    change dist (g β₁) (g β₂) ≤ (2 * ∫ ω, Y ω ∂μ) * dist β₁ β₂
    rw [Real.dist_eq, Real.dist_eq, ← integral_sub
      (integrable_max_sub_sq hY hY2 β₁) (integrable_max_sub_sq hY hY2 β₂)]
    have h_norm : ‖∫ ω, ((max (Y ω - β₁) 0) ^ 2 - (max (Y ω - β₂) 0) ^ 2) ∂μ‖ ≤
        ∫ ω, ‖(max (Y ω - β₁) 0) ^ 2 - (max (Y ω - β₂) 0) ^ 2‖ ∂μ :=
      norm_integral_le_integral_norm _
    have h_mono : ∫ ω, ‖(max (Y ω - β₁) 0) ^ 2 - (max (Y ω - β₂) 0) ^ 2‖ ∂μ ≤
        ∫ ω, 2 * |β₁ - β₂| * Y ω ∂μ := by
      refine integral_mono_ae
        ((integrable_max_sub_sq hY hY2 β₁).sub (integrable_max_sub_sq hY hY2 β₂)).norm
        (hY.const_mul (2 * |β₁ - β₂|)) ?_
      filter_upwards [hY0] with ω hω
      dsimp only [Pi.zero_apply] at hω
      rw [Real.norm_eq_abs]
      calc
        |(max (Y ω - β₁) 0) ^ 2 - (max (Y ω - β₂) 0) ^ 2|
            ≤ 2 * Y ω * |β₁ - β₂| := abs_max_sub_sq_sub_max_sub_sq_le hω hβ₁ hβ₂
        _ = 2 * |β₁ - β₂| * Y ω := by ring
    rw [integral_const_mul] at h_mono
    have h_eq : (2 * |β₁ - β₂|) * ∫ ω, Y ω ∂μ = (2 * ∫ ω, Y ω ∂μ) * |β₁ - β₂| := by ring
    exact h_norm.trans (h_mono.trans_eq h_eq)
  have h_sub : ContinuousOn (fun β : ℝ ↦ g β - β ^ 2) (Set.Ici 0) :=
    h_lip.continuousOn.sub (continuous_pow 2).continuousOn
  have h_eq_fn : renewalThresholdExcessSq μ Y = fun β : ℝ ↦ g β - β ^ 2 := by
    ext β
    rfl
  rw [h_eq_fn]
  exact h_sub

/-- Strict antitonicity of `renewalThresholdExcessSq μ Y` on `[0, ∞)`. -/
theorem strictAntiOn_renewalThresholdExcessSq (hY0 : 0 ≤ᵐ[μ] Y)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) :
    StrictAntiOn (renewalThresholdExcessSq μ Y) (Set.Ici 0) := by
  have hY : Integrable Y μ := integrable_of_nonneg_of_sq hY0 hY2
  intro β₁ hβ₁ β₂ _ hlt
  rw [renewalThresholdExcessSq_def, renewalThresholdExcessSq_def]
  have h_int : ∫ ω, (max (Y ω - β₂) 0) ^ 2 ∂μ ≤
      ∫ ω, (max (Y ω - β₁) 0) ^ 2 ∂μ := by
    refine integral_mono (integrable_max_sub_sq hY hY2 β₂)
      (integrable_max_sub_sq hY hY2 β₁) fun ω ↦ ?_
    have h_max : max (Y ω - β₂) 0 ≤ max (Y ω - β₁) 0 :=
      max_le_max (sub_le_sub_left hlt.le (Y ω)) le_rfl
    exact pow_le_pow_left₀ (le_max_right _ _) h_max 2
  have h_sq : β₁ ^ 2 < β₂ ^ 2 := by
    have h0 : (0 : ℝ) ≤ β₁ := hβ₁
    nlinarith
  linarith

end IntegrabilityAndMonotonicity

section ThresholdExistenceAndBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integral_max_sq_sub_two_mul_eq {Y : Ω → ℝ}
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) (β : ℝ) :
    renewalThresholdExcessSq μ Y β =
      (∫ ω, (max (Y ω) β) ^ 2 ∂μ) - 2 * β * ∫ ω, max (Y ω) β ∂μ := by
  rw [renewalThresholdExcessSq_def]
  have h_const : ∫ _ : Ω, β ^ 2 ∂μ = β ^ 2 := by
    simp [integral_const, probReal_univ]
  rw [← h_const, ← integral_sub (integrable_max_sub_sq hY hY2 β) (integrable_const (β ^ 2))]
  simp_rw [← max_sq_sub_two_mul_eq β]
  rw [integral_sub (integrable_max_const_sq hY hY2 β)
    ((integrable_max_const hY β).const_mul (2 * β)), integral_const_mul]

/-- Equivalence between `renewalThresholdExcessSq μ Y β = 0` and the fixed-point equation
`∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β)` for `β > 0`. -/
theorem renewalThresholdExcessSq_eq_zero_iff {Y : Ω → ℝ}
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    {β : ℝ} (hβ : 0 < β) :
    renewalThresholdExcessSq μ Y β = 0 ↔
      ∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β) := by
  rw [integral_max_sq_sub_two_mul_eq hY hY2 β, sub_eq_zero]
  have h2β : (0 : ℝ) < 2 * β := by positivity
  rw [eq_div_iff h2β.ne']
  constructor <;> intro h <;> linarith

/-- Existence and uniqueness of the positive renewal AoI threshold $\beta^* > 0$. -/
theorem existsUnique_pos_renewalAoIThreshold {Y : Ω → ℝ}
    (hY0 : 0 ≤ᵐ[μ] Y) (hYpos : 0 < ∫ ω, Y ω ∂μ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) :
    ∃! β : ℝ, 0 < β ∧
      ∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β) := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · let m := ∫ ω, Y ω ∂μ
    have h_var : 0 ≤ ∫ ω, (Y ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have h_expand : (fun ω ↦ (Y ω - m) ^ 2) =
        fun ω ↦ (Y ω) ^ 2 - 2 * m * Y ω + m ^ 2 := by
      ext ω
      ring
    have h_int_sub : Integrable (fun ω ↦ (Y ω) ^ 2 - 2 * m * Y ω) μ :=
      hY2.sub (hY.const_mul (2 * m))
    have h_const_m2 : ∫ _ : Ω, m ^ 2 ∂μ = m ^ 2 := by
      simp [integral_const, probReal_univ]
    have h_sq_ge : m ^ 2 ≤ ∫ ω, (Y ω) ^ 2 ∂μ := by
      rw [h_expand, integral_add h_int_sub (integrable_const (m ^ 2)),
        integral_sub hY2 (hY.const_mul (2 * m)), integral_const_mul, h_const_m2] at h_var
      linarith
    have hf0_pos : 0 < renewalThresholdExcessSq μ Y 0 := by
      rw [renewalThresholdExcessSq_zero_of_nonneg hY0]
      exact lt_of_lt_of_le (sq_pos_of_pos hYpos) h_sq_ge
    let B : ℝ := (∫ ω, (Y ω) ^ 2 ∂μ) + 1
    have hB_pos : 0 < B := by
      have h_y2_pos : 0 < ∫ ω, (Y ω) ^ 2 ∂μ := lt_of_lt_of_le (sq_pos_of_pos hYpos) h_sq_ge
      linarith
    have hfB_neg : renewalThresholdExcessSq μ Y B < 0 := by
      rw [renewalThresholdExcessSq_def]
      have h_le_y2 : ∫ ω, (max (Y ω - B) 0) ^ 2 ∂μ ≤ ∫ ω, (Y ω) ^ 2 ∂μ := by
        refine integral_mono_ae (integrable_max_sub_sq hY hY2 B) hY2 ?_
        filter_upwards [hY0] with ω hω
        dsimp only [Pi.zero_apply] at hω
        have h1 : 0 ≤ max (Y ω - B) 0 := le_max_right _ _
        have h2 : max (Y ω - B) 0 ≤ Y ω := max_le (sub_le_self (Y ω) hB_pos.le) hω
        exact pow_le_pow_left₀ h1 h2 2
      have h_B2 : B - 1 < B ^ 2 := by
        have h_B_gt : 1 < B := by
          have h_y2_pos : 0 < ∫ ω, (Y ω) ^ 2 ∂μ := lt_of_lt_of_le (sq_pos_of_pos hYpos) h_sq_ge
          linarith
        nlinarith
      linarith
    have h_cont : ContinuousOn (renewalThresholdExcessSq μ Y) (Set.Icc 0 B) :=
      (continuousOn_renewalThresholdExcessSq hY0 hY hY2).mono Set.Icc_subset_Ici_self
    obtain ⟨β, hβ_mem, hβ_zero⟩ :=
      intermediate_value_Icc' hB_pos.le h_cont ⟨hfB_neg.le, hf0_pos.le⟩
    have hβ_ne : β ≠ 0 := by
      rintro rfl
      linarith
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ_mem.1 (Ne.symm hβ_ne)
    exact ⟨β, hβ_pos, (renewalThresholdExcessSq_eq_zero_iff hY hY2 hβ_pos).mp hβ_zero⟩
  · rintro β₁ β₂ ⟨hβ₁, h1⟩ ⟨hβ₂, h2⟩
    have hz1 := (renewalThresholdExcessSq_eq_zero_iff hY hY2 hβ₁).mpr h1
    have hz2 := (renewalThresholdExcessSq_eq_zero_iff hY hY2 hβ₂).mpr h2
    exact (strictAntiOn_renewalThresholdExcessSq hY0 hY2).injOn
      hβ₁.le hβ₂.le (hz1.trans hz2.symm)

/-- Positivity of `renewalAoIThreshold μ Y`. -/
theorem renewalAoIThreshold_pos {Y : Ω → ℝ}
    (hY0 : 0 ≤ᵐ[μ] Y) (hYpos : 0 < ∫ ω, Y ω ∂μ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) :
    0 < renewalAoIThreshold μ Y :=
  (Classical.epsilon_spec (existsUnique_pos_renewalAoIThreshold hY0 hYpos hY hY2).exists).1

/-- Fixed-point integral equation satisfied by `renewalAoIThreshold μ Y`. -/
theorem integral_max_renewalAoIThreshold_eq {Y : Ω → ℝ}
    (hY0 : 0 ≤ᵐ[μ] Y) (hYpos : 0 < ∫ ω, Y ω ∂μ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) :
    ∫ ω, max (Y ω) (renewalAoIThreshold μ Y) ∂μ =
      (∫ ω, (max (Y ω) (renewalAoIThreshold μ Y)) ^ 2 ∂μ) /
        (2 * renewalAoIThreshold μ Y) :=
  (Classical.epsilon_spec (existsUnique_pos_renewalAoIThreshold hY0 hYpos hY hY2).exists).2

/-- Uniqueness characterization of `renewalAoIThreshold μ Y`: any `β > 0` solving the fixed-point
equation equals `renewalAoIThreshold μ Y`. -/
theorem eq_renewalAoIThreshold_of_eq {Y : Ω → ℝ}
    (hY0 : 0 ≤ᵐ[μ] Y) (hYpos : 0 < ∫ ω, Y ω ∂μ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    {β : ℝ} (hβ : 0 < β)
    (h_eq : ∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β)) :
    β = renewalAoIThreshold μ Y := by
  obtain ⟨β₀, _, h_uniq⟩ := existsUnique_pos_renewalAoIThreshold hY0 hYpos hY hY2
  have h1 := h_uniq β ⟨hβ, h_eq⟩
  have h2 := h_uniq (renewalAoIThreshold μ Y)
    ⟨renewalAoIThreshold_pos hY0 hYpos hY hY2,
     integral_max_renewalAoIThreshold_eq hY0 hYpos hY hY2⟩
  exact h1.trans h2.symm

/-- The renewal AoI ratio of the threshold policy `max (Y ω) (renewalAoIThreshold μ Y)` equals
`renewalAoIThreshold μ Y`. -/
theorem renewalAoIRatio_max_threshold_eq {Y : Ω → ℝ}
    (hY0 : 0 ≤ᵐ[μ] Y) (hYpos : 0 < ∫ ω, Y ω ∂μ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) :
    renewalAoIRatio μ (fun ω ↦ max (Y ω) (renewalAoIThreshold μ Y)) =
      renewalAoIThreshold μ Y := by
  set β := renewalAoIThreshold μ Y
  have hβ_pos : 0 < β := renewalAoIThreshold_pos hY0 hYpos hY hY2
  have h_eq : ∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β) :=
    integral_max_renewalAoIThreshold_eq hY0 hYpos hY hY2
  have h_sq_pos : 0 < ∫ ω, (max (Y ω) β) ^ 2 ∂μ := by
    have h_const : ∫ _ : Ω, β ^ 2 ∂μ = β ^ 2 := by
      simp [integral_const, probReal_univ]
    have h_le : ∫ _ : Ω, β ^ 2 ∂μ ≤ ∫ ω, (max (Y ω) β) ^ 2 ∂μ :=
      integral_mono (integrable_const _) (integrable_max_const_sq hY hY2 β) fun ω ↦
        pow_le_pow_left₀ hβ_pos.le (le_max_right _ _) 2
    linarith [sq_pos_of_pos hβ_pos]
  rw [renewalAoIRatio_def, h_eq]
  field_simp

/-- Single-cycle optimality bound: for any `U` dominating `Y` a.e. with positive mean and finite
second moment, `renewalAoIThreshold μ Y ≤ renewalAoIRatio μ U`. -/
theorem renewalAoIThreshold_le_renewalAoIRatio {Y U : Ω → ℝ}
    (hY0 : 0 ≤ᵐ[μ] Y) (hYpos : 0 < ∫ ω, Y ω ∂μ)
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    (hYU : Y ≤ᵐ[μ] U) (hUpos : 0 < ∫ ω, U ω ∂μ)
    (hU : Integrable U μ) (hU2 : Integrable (fun ω ↦ (U ω) ^ 2) μ) :
    renewalAoIThreshold μ Y ≤ renewalAoIRatio μ U := by
  set β := renewalAoIThreshold μ Y
  have hβ_pos : 0 < β := renewalAoIThreshold_pos hY0 hYpos hY hY2
  have hβ_eq : ∫ ω, max (Y ω) β ∂μ = (∫ ω, (max (Y ω) β) ^ 2 ∂μ) / (2 * β) :=
    integral_max_renewalAoIThreshold_eq hY0 hYpos hY hY2
  have h_zero : ∫ ω, ((max (Y ω) β) ^ 2 - 2 * β * max (Y ω) β) ∂μ = 0 := by
    rw [integral_sub (integrable_max_const_sq hY hY2 β)
      ((integrable_max_const hY β).const_mul (2 * β)), integral_const_mul]
    rw [eq_div_iff (by positivity)] at hβ_eq
    linarith
  have h_mono : ∫ ω, ((max (Y ω) β) ^ 2 - 2 * β * max (Y ω) β) ∂μ ≤
      ∫ ω, ((U ω) ^ 2 - 2 * β * U ω) ∂μ := by
    refine integral_mono_ae
      ((integrable_max_const_sq hY hY2 β).sub ((integrable_max_const hY β).const_mul (2 * β)))
      (hU2.sub (hU.const_mul (2 * β))) ?_
    filter_upwards [hYU] with ω hω
    exact max_sq_sub_two_mul_le β (Y ω) (U ω) hω
  have h_rhs : ∫ ω, ((U ω) ^ 2 - 2 * β * U ω) ∂μ =
      (∫ ω, (U ω) ^ 2 ∂μ) - 2 * β * ∫ ω, U ω ∂μ := by
    rw [integral_sub hU2 (hU.const_mul (2 * β)), integral_const_mul]
  rw [renewalAoIRatio_def, le_div_iff₀ (by positivity)]
  linarith

private lemma cesaro_lower_bound_aux (Y U : ℕ → Ω → ℝ)
    (hY0 : ∀ k, 0 ≤ᵐ[μ] Y k) (hY0_int : Integrable (Y 0) μ)
    (hY0_sq : Integrable (fun ω ↦ (Y 0 ω) ^ 2) μ)
    (hY1_pos : 0 < ∫ ω, Y 1 ω ∂μ)
    (h_ident : ∀ k ≥ 1, IdentDistrib (Y k) (Y 1) μ μ)
    (hYU : ∀ k ≥ 1, Y (k - 1) ≤ᵐ[μ] U k)
    (hU_int : ∀ k ≥ 1, Integrable (U k) μ)
    (hU_sq : ∀ k ≥ 1, Integrable (fun ω ↦ (U k ω) ^ 2) μ) :
    ∃ c₁ : ℝ, ∀ n ≥ 2,
      0 < ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ ∧
      renewalAoIThreshold μ (Y 1) +
        c₁ / (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) ≤
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) ∧
      ((n : ℝ) - 1) * ∫ ω, Y 1 ω ∂μ ≤ ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ := by
  have hY1_int : Integrable (Y 1) μ := by
    by_contra h_not
    exact hY1_pos.ne' (integral_undef h_not)
  have hY1_sq : Integrable (fun ω ↦ (Y 1 ω) ^ 2) μ := by
    refine (hU_sq 2 (by omega)).mono' (hY1_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hY0 1, hYU 2 (by omega)] with ω h1 h2
    dsimp only [Pi.zero_apply] at h1
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h1 h2 2
  set β := renewalAoIThreshold μ (Y 1)
  have hβ_pos : 0 < β := renewalAoIThreshold_pos (hY0 1) hY1_pos hY1_int hY1_sq
  have hβ_eq : ∫ ω, max (Y 1 ω) β ∂μ = (∫ ω, (max (Y 1 ω) β) ^ 2 ∂μ) / (2 * β) :=
    integral_max_renewalAoIThreshold_eq (hY0 1) hY1_pos hY1_int hY1_sq
  have h_zero_1 : ∫ ω, ((max (Y 1 ω) β) ^ 2 - 2 * β * max (Y 1 ω) β) ∂μ = 0 := by
    rw [integral_sub (integrable_max_const_sq hY1_int hY1_sq β)
      ((integrable_max_const hY1_int β).const_mul (2 * β)), integral_const_mul]
    rw [eq_div_iff (by positivity)] at hβ_eq
    linarith
  let c₁ : ℝ := ∫ ω, ((max (Y 0 ω) β) ^ 2 - 2 * β * max (Y 0 ω) β) ∂μ
  refine ⟨c₁, fun n hn ↦ ?_⟩
  have h_split : ∀ f : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 n, f k = f 1 + ∑ k ∈ Finset.Icc 2 n, f k := by
    intro f
    have h_icc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h_icc, Finset.sum_insert (by simp)]
  have hU1_nonneg : 0 ≤ ∫ ω, U 1 ω ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hY0 0, hYU 1 (by omega)] with ω h1 h2
    exact le_trans h1 h2
  have hUk_ge : ∀ k ∈ Finset.Icc 2 n, ∫ ω, Y 1 ω ∂μ ≤ ∫ ω, U k ω ∂μ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hid : IdentDistrib (Y (k - 1)) (Y 1) μ μ := h_ident (k - 1) (by omega)
    rw [← hid.integral_eq]
    exact integral_mono_ae (hid.integrable_iff.mpr hY1_int)
      (hU_int k (by omega)) (hYU k (by omega))
  have hB_ge : ((n : ℝ) - 1) * ∫ ω, Y 1 ω ∂μ ≤ ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ := by
    rw [h_split]
    have h_sum_ge : ∑ _k ∈ Finset.Icc 2 n, ∫ ω, Y 1 ω ∂μ ≤
        ∑ k ∈ Finset.Icc 2 n, ∫ ω, U k ω ∂μ :=
      Finset.sum_le_sum hUk_ge
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h_sum_ge
    have h_cast : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hn1 : 1 ≤ n := by omega
      have hn2 : n + 1 - 2 = n - 1 := by omega
      rw [hn2, Nat.cast_sub hn1, Nat.cast_one]
    rw [h_cast] at h_sum_ge
    linarith
  have hB_pos : 0 < ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ := by
    have hn_gt : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    exact lt_of_lt_of_le (mul_pos hn_gt hY1_pos) hB_ge
  refine ⟨hB_pos, ?_, hB_ge⟩
  have hc₁_le : c₁ ≤ (∫ ω, (U 1 ω) ^ 2 ∂μ) - 2 * β * ∫ ω, U 1 ω ∂μ := by
    have h_mono : c₁ ≤ ∫ ω, ((U 1 ω) ^ 2 - 2 * β * U 1 ω) ∂μ := by
      refine integral_mono_ae
        ((integrable_max_const_sq hY0_int hY0_sq β).sub
          ((integrable_max_const hY0_int β).const_mul (2 * β)))
        ((hU_sq 1 (by omega)).sub ((hU_int 1 (by omega)).const_mul (2 * β))) ?_
      filter_upwards [hYU 1 (by omega)] with ω hω
      exact max_sq_sub_two_mul_le β (Y 0 ω) (U 1 ω) hω
    rwa [integral_sub (hU_sq 1 (by omega)) ((hU_int 1 (by omega)).const_mul (2 * β)),
      integral_const_mul] at h_mono
  have hk_ge_zero : ∀ k ∈ Finset.Icc 2 n,
      0 ≤ (∫ ω, (U k ω) ^ 2 ∂μ) - 2 * β * ∫ ω, U k ω ∂μ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hid : IdentDistrib (Y (k - 1)) (Y 1) μ μ := h_ident (k - 1) (by omega)
    have hYk_int : Integrable (Y (k - 1)) μ := hid.integrable_iff.mpr hY1_int
    have hYk_sq : Integrable (fun ω ↦ (Y (k - 1) ω) ^ 2) μ :=
      (hid.comp (measurable_id.pow_const 2)).integrable_iff.mpr hY1_sq
    have h_zero_k : ∫ ω, ((max (Y (k - 1) ω) β) ^ 2 - 2 * β * max (Y (k - 1) ω) β) ∂μ = 0 := by
      let g : ℝ → ℝ := fun y ↦ (max y β) ^ 2 - 2 * β * max y β
      have hg_meas : Measurable g := by fun_prop
      have h_id_g : IdentDistrib (fun ω ↦ g (Y (k - 1) ω)) (fun ω ↦ g (Y 1 ω)) μ μ :=
        hid.comp hg_meas
      change ∫ ω, g (Y (k - 1) ω) ∂μ = 0
      rw [h_id_g.integral_eq]
      exact h_zero_1
    have h_mono_k : ∫ ω, ((max (Y (k - 1) ω) β) ^ 2 - 2 * β * max (Y (k - 1) ω) β) ∂μ ≤
        ∫ ω, ((U k ω) ^ 2 - 2 * β * U k ω) ∂μ := by
      refine integral_mono_ae
        ((integrable_max_const_sq hYk_int hYk_sq β).sub
          ((integrable_max_const hYk_int β).const_mul (2 * β)))
        ((hU_sq k (by omega)).sub ((hU_int k (by omega)).const_mul (2 * β))) ?_
      filter_upwards [hYU k (by omega)] with ω hω
      exact max_sq_sub_two_mul_le β (Y (k - 1) ω) (U k ω) hω
    rwa [h_zero_k, integral_sub (hU_sq k (by omega)) ((hU_int k (by omega)).const_mul (2 * β)),
      integral_const_mul] at h_mono_k
  have h_sum_diff : c₁ ≤
      (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) -
        2 * β * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ := by
    rw [h_split (fun k ↦ ∫ ω, (U k ω) ^ 2 ∂μ), h_split (fun k ↦ ∫ ω, U k ω ∂μ)]
    have h_tail : 0 ≤ ∑ k ∈ Finset.Icc 2 n,
        ((∫ ω, (U k ω) ^ 2 ∂μ) - 2 * β * ∫ ω, U k ω ∂μ) :=
      Finset.sum_nonneg hk_ge_zero
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h_tail
    linarith
  have h_div : (2 * β * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ + c₁) /
      (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) ≤
      (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
        (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h_eq_add : β + c₁ / (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) =
      (2 * β * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ + c₁) /
        (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) := by
    field_simp
  exact h_eq_add.trans_le h_div

private lemma tendsto_cesaro_denom {μ : Measure Ω}
    (Y U : ℕ → Ω → ℝ) (hY1_pos : 0 < ∫ ω, Y 1 ω ∂μ)
    (h_lb : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) - 1) * ∫ ω, Y 1 ω ∂μ ≤
      ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) :
    Tendsto (fun n : ℕ ↦ 2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) atTop atTop := by
  have h_shift : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (atTop : Filter ℕ) (-1 : ℝ) tendsto_natCast_atTop_atTop
  have h_lin : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * ∫ ω, Y 1 ω ∂μ) atTop atTop :=
    h_shift.atTop_mul_const hY1_pos
  have hB : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) atTop atTop :=
    tendsto_atTop_mono' (atTop : Filter ℕ) (eventually_atTop.2 ⟨2, h_lb⟩) h_lin
  exact hB.const_mul_atTop zero_lt_two

/-- Asymptotic Cesàro renewal lower bound: for identically distributed post-initial cycle demands
`Y k` (`k ≥ 1`) dominated by causal cycle durations `U k`, `renewalAoIThreshold μ (Y 1)` is at
most the `Filter.liminf` of the Cesàro AoI quotients (guarded against `Real.sSup_univ = 0` via
`Filter.IsCoboundedUnder`). -/
theorem renewalAoIThreshold_le_liminf_cesaro (Y U : ℕ → Ω → ℝ)
    (hY0 : ∀ k, 0 ≤ᵐ[μ] Y k) (hY0_int : Integrable (Y 0) μ)
    (hY0_sq : Integrable (fun ω ↦ (Y 0 ω) ^ 2) μ)
    (hY1_pos : 0 < ∫ ω, Y 1 ω ∂μ)
    (h_ident : ∀ k ≥ 1, IdentDistrib (Y k) (Y 1) μ μ)
    (hYU : ∀ k ≥ 1, Y (k - 1) ≤ᵐ[μ] U k)
    (hU_int : ∀ k ≥ 1, Integrable (U k) μ)
    (hU_sq : ∀ k ≥ 1, Integrable (fun ω ↦ (U k ω) ^ 2) μ)
    (h_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
        (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ)) := by isBoundedDefault) :
    renewalAoIThreshold μ (Y 1) ≤
      Filter.liminf (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ)) Filter.atTop := by
  obtain ⟨c₁, hc₁⟩ := cesaro_lower_bound_aux Y U hY0 hY0_int hY0_sq hY1_pos h_ident hYU hU_int hU_sq
  have h_2B_tendsto := tendsto_cesaro_denom Y U hY1_pos (fun n hn ↦ (hc₁ n hn).2.2)
  have h_lhs_tendsto :
      Tendsto (fun n : ℕ ↦ renewalAoIThreshold μ (Y 1) +
        c₁ / (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ))
        atTop (𝓝 (renewalAoIThreshold μ (Y 1))) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (h_2B_tendsto.const_div_atTop c₁)
  have h_ev_le : ∀ᶠ n in atTop,
      renewalAoIThreshold μ (Y 1) +
        c₁ / (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) ≤
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) :=
    eventually_atTop.2 ⟨2, fun n hn ↦ (hc₁ n hn).2.1⟩
  rw [← h_lhs_tendsto.liminf_eq]
  exact Filter.liminf_le_liminf h_ev_le h_lhs_tendsto.isBoundedUnder_ge h_cobdd

/-- Asymptotic Cesàro renewal lower bound under an eventual upper bound
`Filter.IsBoundedUnder (· ≤ ·)`. -/
theorem renewalAoIThreshold_le_liminf_cesaro_of_isBoundedUnder (Y U : ℕ → Ω → ℝ)
    (hY0 : ∀ k, 0 ≤ᵐ[μ] Y k) (hY0_int : Integrable (Y 0) μ)
    (hY0_sq : Integrable (fun ω ↦ (Y 0 ω) ^ 2) μ)
    (hY1_pos : 0 < ∫ ω, Y 1 ω ∂μ)
    (h_ident : ∀ k ≥ 1, IdentDistrib (Y k) (Y 1) μ μ)
    (hYU : ∀ k ≥ 1, Y (k - 1) ≤ᵐ[μ] U k)
    (hU_int : ∀ k ≥ 1, Integrable (U k) μ)
    (hU_sq : ∀ k ≥ 1, Integrable (fun ω ↦ (U k ω) ^ 2) μ)
    (h_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
        (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ))) :
    renewalAoIThreshold μ (Y 1) ≤
      Filter.liminf (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ)) Filter.atTop :=
  renewalAoIThreshold_le_liminf_cesaro Y U hY0 hY0_int hY0_sq hY1_pos h_ident hYU hU_int hU_sq
    h_bdd.isCoboundedUnder_ge

/-- Extended-real (`EReal`) Cesàro renewal lower bound, holding unconditionally without
coboundedness assumptions on the Cesàro sequence. -/
theorem coe_renewalAoIThreshold_le_liminf_cesaro (Y U : ℕ → Ω → ℝ)
    (hY0 : ∀ k, 0 ≤ᵐ[μ] Y k) (hY0_int : Integrable (Y 0) μ)
    (hY0_sq : Integrable (fun ω ↦ (Y 0 ω) ^ 2) μ)
    (hY1_pos : 0 < ∫ ω, Y 1 ω ∂μ)
    (h_ident : ∀ k ≥ 1, IdentDistrib (Y k) (Y 1) μ μ)
    (hYU : ∀ k ≥ 1, Y (k - 1) ≤ᵐ[μ] U k)
    (hU_int : ∀ k ≥ 1, Integrable (U k) μ)
    (hU_sq : ∀ k ≥ 1, Integrable (fun ω ↦ (U k ω) ^ 2) μ) :
    (renewalAoIThreshold μ (Y 1) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦
        (((∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) : ℝ) : EReal)) Filter.atTop := by
  obtain ⟨c₁, hc₁⟩ := cesaro_lower_bound_aux Y U hY0 hY0_int hY0_sq hY1_pos h_ident hYU hU_int hU_sq
  have h_2B_tendsto := tendsto_cesaro_denom Y U hY1_pos (fun n hn ↦ (hc₁ n hn).2.2)
  have h_lhs_tendsto :
      Tendsto (fun n : ℕ ↦ ((renewalAoIThreshold μ (Y 1) +
        c₁ / (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) : ℝ) : EReal))
        atTop (𝓝 (renewalAoIThreshold μ (Y 1) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    simpa only [add_zero] using
      tendsto_const_nhds.add (h_2B_tendsto.const_div_atTop c₁)
  have h_ev_le : ∀ᶠ n in atTop,
      ((renewalAoIThreshold μ (Y 1) +
        c₁ / (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) : ℝ) : EReal) ≤
        (((∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) : ℝ) : EReal) :=
    eventually_atTop.2 ⟨2, fun n hn ↦ EReal.coe_le_coe_iff.mpr (hc₁ n hn).2.1⟩
  rw [← h_lhs_tendsto.liminf_eq]
  exact Filter.liminf_le_liminf h_ev_le

end ThresholdExistenceAndBounds

section ConstantAndSharpness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evaluation of `renewalAoIThreshold` on a positive constant random variable:
`renewalAoIThreshold μ (fun _ ↦ c) = c / 2`. -/
theorem renewalAoIThreshold_const (μ : Measure Ω) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) :
    renewalAoIThreshold μ (fun _ ↦ c) = c / 2 := by
  have hY0 : 0 ≤ᵐ[μ] fun _ : Ω ↦ c := Eventually.of_forall fun _ ↦ hc.le
  have hYpos : 0 < ∫ _ : Ω, c ∂μ := by
    simp [integral_const, probReal_univ, hc]
  have hY : Integrable (fun _ : Ω ↦ c) μ := integrable_const c
  have hY2 : Integrable (fun _ : Ω ↦ c ^ 2) μ := integrable_const (c ^ 2)
  refine (eq_renewalAoIThreshold_of_eq hY0 hYpos hY hY2 (by positivity : 0 < c / 2) ?_).symm
  have hmax : max c (c / 2) = c := max_eq_left (by linarith)
  simp only [hmax, integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp

private lemma sum_Icc_add_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 3) / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp; ring
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_Icc_succ_top (by omega), ih hm1]
      push_cast
      ring

private lemma sum_Icc_add_one_sq_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((n : ℝ) + 3) * ((n : ℝ) + 1) ≤
      3 * ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp; norm_num
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_Icc_succ_top (by omega)]
      have ihm := ih hm1
      push_cast
      nlinarith

/-- Sharpness witness for the `Filter.IsCoboundedUnder` guard in
`renewalAoIThreshold_le_liminf_cesaro`: when `Y k = 1` and `U k = k + 1`, all integral and
dominance hypotheses hold with `renewalAoIThreshold μ (Y 1) = 1 / 2`, while the Cesàro quotient
diverges to `+∞` so its `ℝ`-valued `Filter.liminf` defaults to `Real.sSup_univ = 0`. -/
theorem renewalAoIThreshold_gt_liminf_unbounded (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let Y : ℕ → Ω → ℝ := fun _ _ ↦ 1
    let U : ℕ → Ω → ℝ := fun k _ ↦ (k : ℝ) + 1
    (∀ k, 0 ≤ᵐ[μ] Y k) ∧
    (0 < ∫ ω, Y 1 ω ∂μ) ∧
    (∀ k ≥ 1, IdentDistrib (Y k) (Y 1) μ μ) ∧
    (∀ k ≥ 1, Y (k - 1) ≤ᵐ[μ] U k) ∧
    Filter.liminf (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
        (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ)) Filter.atTop <
      renewalAoIThreshold μ (Y 1) := by
  intro Y U
  refine ⟨fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one, ?_, fun _ _ ↦ IdentDistrib.refl
    aemeasurable_const, ?_, ?_⟩
  · simp [Y, integral_const, probReal_univ]
  · intro k hk
    refine Eventually.of_forall fun _ ↦ ?_
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    dsimp only [Y, U]
    linarith
  · have h_thresh : renewalAoIThreshold μ (Y 1) = 1 / 2 :=
      renewalAoIThreshold_const μ zero_lt_one
    have h_liminf : Filter.liminf (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
          (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ)) Filter.atTop = 0 := by
      rw [Filter.liminf_eq]
      have h_univ : { a : ℝ | ∀ᶠ n in Filter.atTop, a ≤
          (∑ k ∈ Finset.Icc 1 n, ∫ ω, (U k ω) ^ 2 ∂μ) /
            (2 * ∑ k ∈ Finset.Icc 1 n, ∫ ω, U k ω ∂μ) } = Set.univ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, eventually_atTop]
        obtain ⟨N, hN⟩ := exists_nat_gt (3 * a)
        refine ⟨max N 1, fun n hn ↦ ?_⟩
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
        have h_num : ∑ k ∈ Finset.Icc 1 n, ∫ _ : Ω, ((k : ℝ) + 1) ^ 2 ∂μ =
            ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [integral_const, probReal_univ]
        have h_den : ∑ k ∈ Finset.Icc 1 n, ∫ _ : Ω, ((k : ℝ) + 1) ∂μ =
            ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [integral_const, probReal_univ]
        dsimp only [U]
        rw [h_num, h_den, sum_Icc_add_one hn1]
        have h_den_pos : (0 : ℝ) < 2 * ((n : ℝ) * ((n : ℝ) + 3) / 2) := by
          have : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          positivity
        rw [le_div_iff₀ h_den_pos]
        have h_sum2 := sum_Icc_add_one_sq_ge hn1
        have h_n_ge : (n : ℝ) + 1 ≥ 3 * a := by linarith
        have h_prod_nonneg : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 3) := by
          have : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          positivity
        nlinarith [h_sum2, h_n_ge, h_prod_nonneg]
      rw [h_univ]
      exact Real.sSup_univ
    rw [h_thresh, h_liminf]
    norm_num

end ConstantAndSharpness

end PaperLib.ProbabilityTheory
