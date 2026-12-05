module

public import PaperLib.Probability.RandomMatrixUniversality.DysonStepBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Discrete Dyson Edge Single-Step & Nash Dissipation Estimates

Defines the edge-rigidity event, explicit Moser constants, and establishes the coupled OU
single-step good-event/bad-event integral splits and expectation-level Nash dissipation lower
bound used by `DiscreteDysonEdge`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal ENNReal
open MeasureTheory Filter Topology

namespace ProbabilityTheory

/-! ### 1. Public Definitions and Explicit Moser Constants -/

/-- Edge-rigidity event: sorted eigenvalue gaps satisfy
`|λ_i - λ_j| ≤ C_gap * (|i - j| / N)^(2/3) + 2 * ρ`. -/
def dysonRigidityEvent (N : ℕ) (C_gap ρ : ℝ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {A | ∀ i j : Fin N, |realSortedEigenvalues A i - realSortedEigenvalues A j| ≤
    C_gap * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) + 2 * ρ}

/-- Membership characterization for `dysonRigidityEvent`. -/
@[simp] theorem mem_dysonRigidityEvent {N : ℕ} {C_gap ρ : ℝ} {A : Matrix (Fin N) (Fin N) ℝ} :
    A ∈ dysonRigidityEvent N C_gap ρ ↔
      ∀ i j : Fin N, |realSortedEigenvalues A i - realSortedEigenvalues A j| ≤
        C_gap * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) + 2 * ρ :=
  Iff.rfl

/-- `dysonRigidityEvent N C_gap ρ` is measurable. -/
theorem measurableSet_dysonRigidityEvent (N : ℕ) (C_gap ρ : ℝ) :
    MeasurableSet (dysonRigidityEvent N C_gap ρ) := by
  have heq : dysonRigidityEvent N C_gap ρ = ⋂ i : Fin N, ⋂ j : Fin N,
      {A : Matrix (Fin N) (Fin N) ℝ | |realSortedEigenvalues A i - realSortedEigenvalues A j| ≤
        C_gap * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (N : ℝ)) ^ ((2 : ℝ) / 3) + 2 * ρ} := by
    ext A; simp [dysonRigidityEvent]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply i).comp (measurable_realSortedEigenvalues N)).sub
        ((measurable_pi_apply j).comp (measurable_realSortedEigenvalues N)))) measurable_const

/-- Linear dissipation constant for the single-step Nash–Riccati bound. -/
def dysonKappaConst (C_gap : ℝ) : ℝ := edgeNashConst C_gap / 4

/-- Definitional expansion of `dysonKappaConst`. -/
theorem dysonKappaConst_def (C_gap : ℝ) :
    dysonKappaConst C_gap = edgeNashConst C_gap / 4 := (rfl)

/-- Positivity of `dysonKappaConst C_gap` for `0 < C_gap`. -/
theorem dysonKappaConst_pos {C_gap : ℝ} (hC : 0 < C_gap) : 0 < dysonKappaConst C_gap := by
  rw [dysonKappaConst_def]; have := edgeNashConst_pos hC; positivity

/-- Nonlinear dissipation constant for the single-step Nash–Riccati bound. -/
def dysonGammaConst (C_gap : ℝ) : ℝ := edgeNashConst C_gap / 16

/-- Definitional expansion of `dysonGammaConst`. -/
theorem dysonGammaConst_def (C_gap : ℝ) :
    dysonGammaConst C_gap = edgeNashConst C_gap / 16 := (rfl)

/-- Positivity of `dysonGammaConst C_gap` for `0 < C_gap`. -/
theorem dysonGammaConst_pos {C_gap : ℝ} (hC : 0 < C_gap) : 0 < dysonGammaConst C_gap := by
  rw [dysonGammaConst_def]; have := edgeNashConst_pos hC; positivity

/-- Effective crossover-time constant controlling the linear-to-Riccati phase. -/
def dysonCrossoverConst (C_gap : ℝ) : ℝ := (dysonKappaConst C_gap / 40) ^ 2

/-- Definitional expansion of `dysonCrossoverConst`. -/
theorem dysonCrossoverConst_def (C_gap : ℝ) :
    dysonCrossoverConst C_gap = (dysonKappaConst C_gap / 40) ^ 2 := (rfl)

/-- Positivity of `dysonCrossoverConst C_gap` for `0 < C_gap`. -/
theorem dysonCrossoverConst_pos {C_gap : ℝ} (hC : 0 < C_gap) :
    0 < dysonCrossoverConst C_gap := by
  rw [dysonCrossoverConst_def]; have := dysonKappaConst_pos hC; positivity

/-- One-step Moser factor constant `C_step(C_gap)`. -/
def dysonStepConst (C_gap : ℝ) : ℝ := 2 + (12 / dysonGammaConst C_gap) ^ 3

/-- Definitional expansion of `dysonStepConst`. -/
theorem dysonStepConst_def (C_gap : ℝ) :
    dysonStepConst C_gap = 2 + (12 / dysonGammaConst C_gap) ^ 3 := (rfl)

/-- Positivity of `dysonStepConst C_gap` for `0 < C_gap`. -/
theorem dysonStepConst_pos {C_gap : ℝ} (hC : 0 < C_gap) : 0 < dysonStepConst C_gap := by
  rw [dysonStepConst_def]; have := dysonGammaConst_pos hC; positivity

/-- Overall five-step Moser constant `C_moser(C_gap)` appearing in edge relaxation. -/
def dysonMoserConst (C_gap : ℝ) : ℝ := (125 * dysonStepConst C_gap) ^ ((31 : ℝ) / 64)

/-- Definitional expansion of `dysonMoserConst`. -/
theorem dysonMoserConst_def (C_gap : ℝ) :
    dysonMoserConst C_gap = (125 * dysonStepConst C_gap) ^ ((31 : ℝ) / 64) := (rfl)

/-- Positivity of `dysonMoserConst C_gap` for `0 < C_gap`. -/
theorem dysonMoserConst_pos {C_gap : ℝ} (hC : 0 < C_gap) : 0 < dysonMoserConst C_gap := by
  rw [dysonMoserConst_def]; have := dysonStepConst_pos hC; positivity

/-- Explicit bad-event error contribution in `discrete_dyson_edge_relaxation`. -/
def dysonBadErrTerm (C_gap : ℝ) (N : ℕ) (T M_256 p_bad : ℝ) : ℝ :=
  (5 * (1 + (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ 62) *
    ((2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad))) ^ ((1 : ℝ) / 128)

/-- Definitional expansion of `dysonBadErrTerm`. -/
theorem dysonBadErrTerm_def (C_gap : ℝ) (N : ℕ) (T M_256 p_bad : ℝ) :
    dysonBadErrTerm C_gap N T M_256 p_bad =
      (5 * (1 + (dysonStepConst C_gap / ((N : ℝ) * (T / 5) ^ 3)) ^ 62) *
        ((2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad))) ^ ((1 : ℝ) / 128) := (rfl)

/-! ### 2. Private Nash-Expectation and Coupled-OU Moment Helpers -/

private lemma min_nash_lipschitz_sub {κ γ α u e : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hα : 0 < α)
    (hu : 0 ≤ u) (he : 0 ≤ e) :
    min (κ * u) (γ * u ^ (1 + α)) -
      min (κ * max 0 (u - e)) (γ * (max 0 (u - e)) ^ (1 + α)) ≤ (1 + α) * κ * e := by
  have hrpow_diff {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
      x ^ (1 + α) - y ^ (1 + α) ≤ (1 + α) * x ^ α * (x - y) := by
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · simp
    have hx : 0 < x := lt_of_le_of_lt hy hlt
    have hbern : 1 - (1 + α) * (1 - y / x) ≤ (y / x) ^ (1 + α) := by
      by_cases hy0 : y = 0
      · subst hy0; rw [zero_div, Real.zero_rpow (by linarith), sub_zero]; linarith
      have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hderiv : ∀ t ∈ Set.Icc (y / x) 1,
          HasDerivAt (fun r : ℝ ↦ r ^ (1 + α)) ((1 + α) * t ^ α) t := fun t ht ↦ by
        simpa [add_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 + α)
          (Or.inl (lt_of_lt_of_le (div_pos hy_pos hx) ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ ↦ r ^ (1 + α))
        (fun t ↦ (1 + α) * t ^ α) ((div_lt_one hx).mpr hlt)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
      have hc1 : c ^ α ≤ 1 :=
        Real.rpow_le_one (le_trans (div_nonneg hy hx.le) hc.1.le) hc.2.le hα.le
      rw [Real.one_rpow, eq_div_iff (by linarith [hc.1, hc.2] : 1 - y / x ≠ 0)] at hslope
      have hle : (1 + α) * c ^ α * (1 - y / x) ≤ (1 + α) * (1 - y / x) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by linarith [hc.1, hc.2])
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hx.le (1 + α))
    rw [← Real.mul_rpow hx.le (div_nonneg hy hx.le), mul_div_cancel₀ _ hx.ne'] at hmul
    have hxa : x ^ (1 + α) = x ^ α * x := by rw [Real.rpow_add hx, Real.rpow_one, mul_comm]
    have hmul_eq : x ^ (1 + α) * (1 - (1 + α) * (1 - y / x)) =
        x ^ (1 + α) - (1 + α) * x ^ α * (x - y) := by
      rw [hxa]; field_simp [hx.ne']
    linarith
  have hακe : 0 ≤ α * κ * e := by positivity
  by_cases hue : u ≤ e
  · rw [max_eq_left (by linarith), mul_zero, Real.zero_rpow (by linarith), mul_zero, min_self,
      sub_zero]
    exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hue hκ.le])
  push Not at hue; rw [max_eq_right (by linarith : (0 : ℝ) ≤ u - e)]
  set v := u - e; have hv : 0 < v := by linarith
  by_cases h1 : κ * v ≤ γ * v ^ (1 + α)
  · rw [min_eq_left h1]
    have hmin := min_le_left (κ * u) (γ * u ^ (1 + α))
    have hsub : κ * u - κ * v = κ * e := by dsimp only [v]; ring
    linarith
  push Not at h1; rw [min_eq_right h1.le]
  let xstar : ℝ := (κ / γ) ^ (1 / α)
  have hxstar_pos : 0 < xstar := Real.rpow_pos_of_pos (div_pos hκ hγ) _
  have hxstar_pow : xstar ^ α = κ / γ := by
    dsimp only [xstar]
    rw [← Real.rpow_mul (div_pos hκ hγ).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hxstar_eq : γ * xstar ^ (1 + α) = κ * xstar := by
    rw [Real.rpow_add hxstar_pos, Real.rpow_one, mul_comm xstar, ← mul_assoc, hxstar_pow,
      mul_div_cancel₀ _ hγ.ne']
  have hv_lt : v < xstar := by
    have hv_a : γ * v ^ α < κ := lt_of_mul_lt_mul_right (by
      rwa [show (γ * v ^ α) * v = γ * v ^ (1 + α) by
        rw [Real.rpow_add hv, Real.rpow_one]; ring]) hv.le
    by_contra hge; push Not at hge
    have hlt : v ^ α < xstar ^ α := by
      rw [hxstar_pow]; exact (lt_div_iff₀ hγ).mpr (by linarith)
    exact (not_lt.mpr (Real.rpow_le_rpow hxstar_pos.le hge hα.le)) hlt
  by_cases hu_le : u ≤ xstar
  · have hua : γ * u ^ α ≤ κ :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hu_le hα.le) hγ.le).trans_eq
        (by rw [hxstar_pow, mul_div_cancel₀ _ hγ.ne'])
    have hdiff := mul_le_mul_of_nonneg_left (hrpow_diff hv.le (by linarith : v ≤ u)) hγ.le
    have huv : u - v = e := by dsimp only [v]; ring
    rw [huv] at hdiff
    have h2 : γ * ((1 + α) * u ^ α * e) ≤ (1 + α) * κ * e := by
      have : γ * ((1 + α) * u ^ α * e) = (1 + α) * (γ * u ^ α) * e := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hua (by linarith)) he
    have hmin := min_le_right (κ * u) (γ * u ^ (1 + α))
    linarith
  · push Not at hu_le
    have hdiff := mul_le_mul_of_nonneg_left (hrpow_diff hv.le hv_lt.le) hγ.le
    have h1' : γ * ((1 + α) * xstar ^ α * (xstar - v)) = (1 + α) * κ * (xstar - v) := by
      have : γ * ((1 + α) * xstar ^ α * (xstar - v)) =
          (1 + α) * (γ * xstar ^ α) * (xstar - v) := by ring
      rw [this, hxstar_pow, mul_div_cancel₀ _ hγ.ne']
    have h2' : κ * (u - xstar) ≤ (1 + α) * κ * (u - xstar) := by nlinarith
    have h3' : (1 + α) * κ * (u - xstar) + (1 + α) * κ * (xstar - v) = (1 + α) * κ * e := by
      dsimp only [v]; ring
    have hmin := min_le_left (κ * u) (γ * u ^ (1 + α))
    linarith

private lemma expectation_min_nash_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Z : Ω → ℝ} (hYm : Measurable Y) (hZm : Measurable Z)
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hYZ : ∀ ω, Z ω = 0 → Y ω = 0)
    (hY_int : Integrable Y μ) (hZ_int : Integrable Z μ) {κ₀ γ₀ α Z_bd : ℝ}
    (hκ₀ : 0 < κ₀) (hγ₀ : 0 < γ₀) (hα : 0 < α) (hZ_bd : 0 < Z_bd)
    (hZ_le : ∫ ω, Z ω ∂μ ≤ Z_bd) :
    let g := fun ω ↦ min (κ₀ * Y ω) (γ₀ * (Y ω) ^ (1 + α) / (Z ω) ^ α)
    Integrable g μ ∧
      min ((κ₀ / 2) * ∫ ω, Y ω ∂μ)
        ((γ₀ / (2 : ℝ) ^ (1 + α)) * (∫ ω, Y ω ∂μ) ^ (1 + α) / Z_bd ^ α) ≤
      ∫ ω, g ω ∂μ := by
  intro g
  have hgm : Measurable g := (measurable_const.mul hYm).min
    ((measurable_const.mul (hYm.pow_const (1 + α))).div (hZm.pow_const α))
  have hg_nn (ω : Ω) : 0 ≤ g ω :=
    le_min (mul_nonneg hκ₀.le (hY_nn ω)) (div_nonneg (mul_nonneg hγ₀.le
      (Real.rpow_nonneg (hY_nn ω) _)) (Real.rpow_nonneg (hZ_nn ω) _))
  have hg_int : Integrable g μ :=
    (hY_int.const_mul κ₀).mono' hgm.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hg_nn ω)]; exact min_le_left _ _)
  refine ⟨hg_int, ?_⟩
  let A : Set Ω := {ω | κ₀ * Y ω ≤ γ₀ * (Y ω) ^ (1 + α) / (Z ω) ^ α}
  have hAm : MeasurableSet A := measurableSet_le (measurable_const.mul hYm)
    ((measurable_const.mul (hYm.pow_const (1 + α))).div (hZm.pow_const α))
  have hsplit : ∫ ω, Y ω ∂μ = (∫ ω in A, Y ω ∂μ) + ∫ ω in Aᶜ, Y ω ∂μ :=
    (integral_add_compl hAm hY_int).symm
  have hIY_nn : 0 ≤ ∫ ω, Y ω ∂μ := integral_nonneg hY_nn
  by_cases hcase : (1 / 2 : ℝ) * (∫ ω, Y ω ∂μ) ≤ ∫ ω in A, Y ω ∂μ
  · refine (min_le_left _ _).trans
      ((?_ : (κ₀ / 2) * (∫ ω, Y ω ∂μ) ≤ ∫ ω in A, g ω ∂μ).trans
        (setIntegral_le_integral hg_int (.of_forall hg_nn)))
    rw [setIntegral_congr_fun hAm fun ω hω ↦ min_eq_left hω, integral_const_mul]; nlinarith
  · push Not at hcase; refine (min_le_right _ _).trans ?_
    let A' : Set Ω := Aᶜ ∩ {ω | 0 < Z ω}
    have hA'm : MeasurableSet A' := hAm.compl.inter (measurableSet_lt measurable_const hZm)
    have hYA' : ∫ ω in A', Y ω ∂μ = ∫ ω in Aᶜ, Y ω ∂μ := by
      rw [← integral_indicator hA'm, ← integral_indicator hAm.compl]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      by_cases h1 : ω ∈ Aᶜ
      · by_cases h2 : 0 < Z ω
        · simp [A', h1, h2]
        · simp [A', h1, h2, hYZ ω (le_antisymm (not_lt.mp h2) (hZ_nn ω))]
      · simp [A', h1]
    let p : ℝ := 1 + α; let q : ℝ := (1 + α) / α
    have hp_pos : 0 < p := by dsimp only [p]; linarith
    have hq_pos : 0 < q := div_pos hp_pos hα
    have hpq : 1 / p + 1 / q = 1 := by dsimp only [p, q]; field_simp [hα.ne', hp_pos.ne']
    let I : ℝ := ∫ ω in A', g ω ∂μ
    have hI_nn : 0 ≤ I := setIntegral_nonneg hA'm fun ω _ ↦ hg_nn ω
    have hyoung (t : ℝ) (ht : 0 < t) :
        ∫ ω in A', Y ω ∂μ ≤ (1 / p) * (t ^ p / γ₀) * I + (1 / q) * t ^ (-q) * Z_bd := by
      have hpt (ω : Ω) (hω : ω ∈ A') :
          Y ω ≤ (1 / p) * (t ^ p / γ₀) * g ω + (1 / q) * t ^ (-q) * Z ω := by
        have hZpos : 0 < Z ω := hω.2
        have htp_nn : 0 ≤ t ^ p := Real.rpow_nonneg ht.le p
        have htmq_nn : 0 ≤ t ^ (-q) := Real.rpow_nonneg ht.le (-q)
        have hYp_nn : 0 ≤ (Y ω) ^ p := Real.rpow_nonneg (hY_nn ω) p
        have hZa_nn : 0 ≤ (Z ω) ^ α := Real.rpow_nonneg hZpos.le α
        have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one hp_pos.le)
          (div_nonneg zero_le_one hq_pos.le)
          (div_nonneg (mul_nonneg htp_nn hYp_nn) hZa_nn) (mul_nonneg htmq_nn hZpos.le) hpq
        have hαp : α * (1 / p) = 1 / q := by dsimp only [p, q]; field_simp [hα.ne', hp_pos.ne']
        have hlhs : (t ^ p * (Y ω) ^ p / (Z ω) ^ α) ^ (1 / p) * (t ^ (-q) * Z ω) ^ (1 / q) =
            Y ω := by
          rw [Real.div_rpow (mul_nonneg htp_nn hYp_nn) hZa_nn, Real.mul_rpow htp_nn hYp_nn,
            Real.mul_rpow htmq_nn hZpos.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul (hY_nn ω),
            ← Real.rpow_mul hZpos.le, ← Real.rpow_mul ht.le, mul_one_div_cancel hp_pos.ne',
            Real.rpow_one, Real.rpow_one, show (-q) * (1 / q) = -1 by field_simp [hq_pos.ne'],
            Real.rpow_neg_one, hαp]
          have hZp : (Z ω) ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hZpos _).ne'
          field_simp [ht.ne', hZp]
        rw [hlhs] at hgm
        rw [show g ω = γ₀ * (Y ω) ^ p / (Z ω) ^ α from
          min_eq_right (le_of_lt (not_le.mp hω.1))]
        calc Y ω ≤ (1 / p) * (t ^ p * (Y ω) ^ p / (Z ω) ^ α) +
              (1 / q) * (t ^ (-q) * Z ω) := hgm
          _ = _ := by field_simp [hγ₀.ne']
      have hle := integral_mono_ae hY_int.integrableOn
        ((hg_int.integrableOn.const_mul _).add (hZ_int.integrableOn.const_mul _))
        ((ae_restrict_mem hA'm).mono hpt)
      have hadd := integral_add
        ((hg_int.integrableOn (s := A')).const_mul ((1 / p) * (t ^ p / γ₀)))
        ((hZ_int.integrableOn (s := A')).const_mul ((1 / q) * t ^ (-q)))
      rw [integral_const_mul, integral_const_mul] at hadd
      have hZ_bd' : (1 / q) * t ^ (-q) * ∫ ω in A', Z ω ∂μ ≤ (1 / q) * t ^ (-q) * Z_bd :=
        mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral hZ_int (.of_forall hZ_nn)).trans hZ_le) (by positivity)
      exact (hle.trans_eq hadd).trans (add_le_add le_rfl hZ_bd')
    by_cases hI0 : I = 0
    · have hY0 : ∫ ω in A', Y ω ∂μ ≤ 0 := by
        by_contra hpos; push Not at hpos
        let t := ((2 * Z_bd) / (q * ∫ ω in A', Y ω ∂μ)) ^ (1 / q)
        have ht : 0 < t := Real.rpow_pos_of_pos (div_pos (by linarith) (mul_pos hq_pos hpos)) _
        have hle := hyoung t ht
        rw [hI0, mul_zero, zero_add, show t ^ (-q) = (q * ∫ ω in A', Y ω ∂μ) / (2 * Z_bd) by
          dsimp only [t]
          rw [Real.rpow_neg ht.le,
            ← Real.rpow_mul (div_nonneg (by linarith) (mul_pos hq_pos hpos).le),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one, inv_div]] at hle
        rw [show (1 / q) * (q * (∫ ω in A', Y ω ∂μ) / (2 * Z_bd)) * Z_bd =
          (∫ ω in A', Y ω ∂μ) / 2 by field_simp [hZ_bd.ne', hq_pos.ne']] at hle; linarith
      have hIY0 : ∫ ω, Y ω ∂μ = 0 := le_antisymm (by linarith [hYA']) hIY_nn
      rw [hIY0, Real.zero_rpow hp_pos.ne', mul_zero, zero_div]; exact integral_nonneg hg_nn
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    have hpq_mul : p + q = p * q := by dsimp only [p, q]; field_simp [hα.ne']; ring
    let t := (γ₀ * Z_bd / I) ^ (1 / (p + q))
    have hle := hyoung t (Real.rpow_pos_of_pos (by positivity) _)
    have hbase_nn : 0 ≤ γ₀ * Z_bd / I := by positivity
    have htp : t ^ p / γ₀ * I = (I / γ₀) ^ (1 / p) * Z_bd ^ (1 / q) := by
      dsimp only [t]
      rw [← Real.rpow_mul hbase_nn, show 1 / (p + q) * p = 1 / q by
          rw [hpq_mul]; field_simp [hp_pos.ne', hq_pos.ne'],
        Real.div_rpow (by positivity) hI_pos.le, Real.mul_rpow hγ₀.le hZ_bd.le,
        Real.div_rpow hI_pos.le hγ₀.le]
      have hI1 : I / I ^ (1 / q) = I ^ (1 / p) := by
        calc I / I ^ (1 / q) = I ^ (1 : ℝ) / I ^ (1 / q) := by rw [Real.rpow_one]
          _ = I ^ (1 - 1 / q) := (Real.rpow_sub hI_pos _ _).symm
          _ = I ^ (1 / p) := by congr 1; linarith
      have hγ1 : γ₀ ^ (1 / q) / γ₀ = (γ₀ ^ (1 / p))⁻¹ := by
        calc γ₀ ^ (1 / q) / γ₀ = γ₀ ^ (1 / q) / γ₀ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = γ₀ ^ (1 / q - 1) := (Real.rpow_sub hγ₀ _ _).symm
          _ = γ₀ ^ (-(1 / p)) := by congr 1; linarith
          _ = (γ₀ ^ (1 / p))⁻¹ := Real.rpow_neg hγ₀.le _
      calc γ₀ ^ (1 / q) * Z_bd ^ (1 / q) / I ^ (1 / q) / γ₀ * I
          = (γ₀ ^ (1 / q) / γ₀) * (I / I ^ (1 / q)) * Z_bd ^ (1 / q) := by ring
        _ = _ := by rw [hγ1, hI1]; ring
    have htq : t ^ (-q) * Z_bd = (I / γ₀) ^ (1 / p) * Z_bd ^ (1 / q) := by
      dsimp only [t]
      rw [← Real.rpow_mul hbase_nn, show 1 / (p + q) * (-q) = -(1 / p) by
          rw [hpq_mul]; field_simp [hp_pos.ne', hq_pos.ne'],
        Real.rpow_neg hbase_nn, ← Real.inv_rpow hbase_nn, inv_div,
        Real.div_rpow hI_pos.le (by positivity), Real.mul_rpow hγ₀.le hZ_bd.le,
        Real.div_rpow hI_pos.le hγ₀.le]
      have hZ1 : Z_bd / Z_bd ^ (1 / p) = Z_bd ^ (1 / q) := by
        calc Z_bd / Z_bd ^ (1 / p) = Z_bd ^ (1 : ℝ) / Z_bd ^ (1 / p) := by rw [Real.rpow_one]
          _ = Z_bd ^ (1 - 1 / p) := (Real.rpow_sub hZ_bd _ _).symm
          _ = Z_bd ^ (1 / q) := by congr 1; linarith
      calc I ^ (1 / p) / (γ₀ ^ (1 / p) * Z_bd ^ (1 / p)) * Z_bd
          = (I ^ (1 / p) / γ₀ ^ (1 / p)) * (Z_bd / Z_bd ^ (1 / p)) := by ring
        _ = _ := by rw [hZ1]
    rw [mul_assoc (1 / p), htp, mul_assoc (1 / q), htq, ← add_mul, hpq, one_mul] at hle
    have hhalf : ((1 / 2 : ℝ) * ∫ ω, Y ω ∂μ) ^ p ≤ (I / γ₀) * Z_bd ^ α := by
      calc ((1 / 2 : ℝ) * ∫ ω, Y ω ∂μ) ^ p
          ≤ ((I / γ₀) ^ (1 / p) * Z_bd ^ (1 / q)) ^ p :=
            Real.rpow_le_rpow (by positivity) (by linarith [hYA']) hp_pos.le
        _ = (I / γ₀) * Z_bd ^ α := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul hZ_bd.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
              show (1 / q) * p = α by dsimp only [p, q]; field_simp [hα.ne', hp_pos.ne']]
    rw [Real.mul_rpow (by norm_num) hIY_nn, one_div, Real.inv_rpow (by norm_num)] at hhalf
    have hmul := mul_le_mul_of_nonneg_left hhalf hγ₀.le
    have hsimp_r : γ₀ * (I / γ₀ * Z_bd ^ α) = I * Z_bd ^ α := by field_simp [hγ₀.ne']
    have hsimp_l : γ₀ * ((2 : ℝ) ^ p)⁻¹ * (∫ ω, Y ω ∂μ) ^ p =
        (γ₀ / (2 : ℝ) ^ (1 + α)) * (∫ ω, Y ω ∂μ) ^ (1 + α) := by dsimp only [p]; ring
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hZ_bd α)).mpr (by linarith)).trans
      (setIntegral_le_integral hg_int (.of_forall hg_nn))

private lemma measurable_dysonMomentPow_pair (N q s : ℕ) :
    Measurable (fun p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ↦
      dysonMomentPow q s (fun i ↦
        realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i)) := by
  simp_rw [dysonMomentPow_def]
  exact (Finset.measurable_sum _ fun i _ ↦ (((measurable_pi_apply i).comp
    ((measurable_realSortedEigenvalues N).comp measurable_fst)).sub ((measurable_pi_apply i).comp
    ((measurable_realSortedEigenvalues N).comp measurable_snd))).pow_const (2 * q)).pow_const s

private lemma coupledOU_inc_law {N M k : ℕ} (S₀ : Matrix (Fin N) (Fin N) ℝ) (hk : k < M) :
    (coupledOUMeasure S₀ M).map (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) =
      gaussianMatrixMeasure N := by
  have hm_ev : Measurable (fun g : Fin M → (Fin N × Fin N → ℝ) ↦ g ⟨k, hk⟩) :=
    measurable_pi_apply (⟨k, hk⟩ : Fin M)
  have hcomp : (fun ω : CoupledOUSpace N M ↦ ω.2.2 ⟨k, hk⟩) =
      (fun g : Fin M → (Fin N × Fin N → ℝ) ↦ g ⟨k, hk⟩) ∘ (Prod.snd ∘ Prod.snd) := rfl
  rw [hcomp, ← Measure.map_map hm_ev (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd, coupledOUMeasure_def,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul,
    (measurePreserving_eval (fun _ : Fin M ↦ gaussianMatrixMeasure N) ⟨k, hk⟩).map_eq]

private lemma measurableSet_min_gap_lt (N : ℕ) (δ : ℝ) :
    MeasurableSet {A : Matrix (Fin N) (Fin N) ℝ |
      ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ} := by
  have heq : {A : Matrix (Fin N) (Fin N) ℝ |
      ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ} =
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ (_ : i ≠ j),
        {A : Matrix (Fin N) (Fin N) ℝ |
          |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ} := by
    ext A; simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt (continuous_abs.measurable.comp
      (((measurable_pi_apply i).comp (measurable_realSortedEigenvalues N)).sub
        ((measurable_pi_apply j).comp (measurable_realSortedEigenvalues N)))) measurable_const

private lemma measurableSet_isHermitian (N : ℕ) :
    MeasurableSet {A : Matrix (Fin N) (Fin N) ℝ | A.IsHermitian} := by
  have heq : {A : Matrix (Fin N) (Fin N) ℝ | A.IsHermitian} =
      ⋂ i : Fin N, ⋂ j : Fin N, {A : Matrix (Fin N) (Fin N) ℝ | A j i = A i j} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨fun h i j ↦ by
        have := congrFun (congrFun h i) j; simpa [Matrix.transpose_apply] using this,
      fun h ↦ Matrix.ext fun i j ↦ by simpa [Matrix.transpose_apply] using h i j⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply j))
      ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Integrability of the coupled-OU Dyson moment observable and its square when
`2 * q * s = 128`. -/
theorem dysonMomentPow_coupledOU_integrable {N q s M k : ℕ} (hqs : 2 * q * s = 128)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {b : ℝ} (hb : 0 < b)
    (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T : ℝ} (hT : 0 ≤ T) (hM : 1 ≤ M) (hk : k ≤ M) :
    let Φ := fun ω : CoupledOUSpace N M ↦ dysonMomentPow q s (fun i ↦
      realSortedEigenvalues (coupledOUH T M k ω) i - realSortedEigenvalues (coupledOUW T M k ω) i)
    Integrable Φ (coupledOUMeasure S₀ M) ∧
      Integrable (fun ω ↦ Φ ω ^ 2) (coupledOUMeasure S₀ M) := by
  intro Φ
  have hΦm : Measurable Φ := (measurable_dysonMomentPow_pair N q s).comp
    ((measurable_coupledOUH T M k).prodMk (measurable_coupledOUW T M k))
  obtain ⟨_, _, _, hm128⟩ := coupledOU_l2_opNorm_moments (N := N) 128 hb hS₀
  obtain ⟨hiH1, _, hiW1, _⟩ := hm128 T hT M hM k hk
  obtain ⟨_, _, _, hm256⟩ := coupledOU_l2_opNorm_moments (N := N) 256 hb hS₀
  obtain ⟨hiH2, _, hiW2, _⟩ := hm256 T hT M hM k hk
  refine ⟨((hiH1.add hiW1).const_mul ((N : ℝ) ^ s * (2 : ℝ) ^ 128)).mono' hΦm.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_),
    ((hiH2.add hiW2).const_mul ((N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256)).mono'
      (hΦm.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (dysonMomentPow_nonneg _ _ _)]
    exact (dysonMomentPow_le_norm_pow hqs (isHermitian_coupledOUH T M k ω)
      (isHermitian_coupledOUW T M k ω)).1
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (dysonMomentPow_le_norm_pow hqs (isHermitian_coupledOUH T M k ω)
      (isHermitian_coupledOUW T M k ω)).2

/-- Second-moment upper bound for the coupled-OU Dyson moment observable under a 256th operator
norm moment bound `M_256`. -/
theorem dysonMomentPow_coupledOU_sq_integral_le {N q s M k : ℕ} (hqs : 2 * q * s = 128)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {b : ℝ} (hb : 0 < b)
    (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T M_256 : ℝ} (hT : 0 ≤ T) (hM : 1 ≤ M) (hk : k ≤ M)
    (hMomH : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256 ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ M_256)
    (hMomW : ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N ≤ M_256) :
    ∫ ω, (dysonMomentPow q s (fun i ↦
      realSortedEigenvalues (coupledOUH T M k ω) i -
        realSortedEigenvalues (coupledOUW T M k ω) i)) ^ 2 ∂coupledOUMeasure S₀ M ≤
      2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256 := by
  let μ := coupledOUMeasure S₀ M
  obtain ⟨_, hΦ2_int⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀ hT hM hk
  obtain ⟨_, _, _, hm256⟩ := coupledOU_l2_opNorm_moments (N := N) 256 hb hS₀
  obtain ⟨hiH2, _, hiW2, _⟩ := hm256 T hT M hM k hk
  have ht_mem : (k : ℝ) * (T / (M : ℝ)) ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    have hle : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    calc (k : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = T := mul_div_cancel₀ T hMpos.ne'
  have hH_eq : ∫ ω, ‖coupledOUH T M k ω‖ ^ 256 ∂μ ≤ M_256 := by
    have hf : AEStronglyMeasurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ‖A‖ ^ 256)
        (μ.map (coupledOUH T M k)) := (continuous_norm.pow 256).aestronglyMeasurable
    calc ∫ ω, ‖coupledOUH T M k ω‖ ^ 256 ∂μ
        = ∫ A, ‖A‖ ^ 256 ∂(μ.map (coupledOUH T M k)) :=
          (integral_map (measurable_coupledOUH T M k).aemeasurable hf).symm
      _ = ∫ A, ‖A‖ ^ 256 ∂((gaussEnsembleMeasure (ouVarianceMatrix S₀
            ((k : ℝ) * (T / (M : ℝ))))).map symmRealMatrixOfCoords) := by
          rw [law_coupledOUH (fun i j ↦ (hS₀ i j).1) hT hM k hk]
      _ = ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256
            ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ ((k : ℝ) * (T / (M : ℝ)))) :=
          integral_map (continuous_symmRealMatrixOfCoords N).measurable.aemeasurable
            (continuous_norm.pow 256).aestronglyMeasurable
      _ ≤ M_256 := hMomH _ ht_mem
  have hW_eq : ∫ ω, ‖coupledOUW T M k ω‖ ^ 256 ∂μ ≤ M_256 := by
    have hf : AEStronglyMeasurable (fun A : Matrix (Fin N) (Fin N) ℝ ↦ ‖A‖ ^ 256)
        (μ.map (coupledOUW T M k)) := (continuous_norm.pow 256).aestronglyMeasurable
    calc ∫ ω, ‖coupledOUW T M k ω‖ ^ 256 ∂μ
        = ∫ A, ‖A‖ ^ 256 ∂(μ.map (coupledOUW T M k)) :=
          (integral_map (measurable_coupledOUW T M k).aemeasurable hf).symm
      _ = ∫ A, ‖A‖ ^ 256 ∂((gaussianMatrixMeasure N).map (goeScaledMatrix N)) := by
          rw [law_coupledOUW S₀ hT hM k hk]
      _ = ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N :=
          integral_map (measurable_goeScaledMatrix N).aemeasurable
            (continuous_norm.pow 256).aestronglyMeasurable
      _ ≤ M_256 := hMomW
  calc ∫ ω, (dysonMomentPow q s _) ^ 2 ∂μ
      ≤ ∫ ω, (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 *
          (‖coupledOUH T M k ω‖ ^ 256 + ‖coupledOUW T M k ω‖ ^ 256) ∂μ :=
        integral_mono hΦ2_int ((hiH2.add hiW2).const_mul _) fun ω ↦
          (dysonMomentPow_le_norm_pow hqs (isHermitian_coupledOUH T M k ω)
            (isHermitian_coupledOUW T M k ω)).2
    _ = (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 *
          ((∫ ω, ‖coupledOUH T M k ω‖ ^ 256 ∂μ) + ∫ ω, ‖coupledOUW T M k ω‖ ^ 256 ∂μ) := by
        rw [integral_const_mul, integral_add hiH2 hiW2]
    _ ≤ (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * (M_256 + M_256) :=
        mul_le_mul_of_nonneg_left (add_le_add hH_eq hW_eq) (by positivity)
    _ = 2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256 := by ring

/-- Good-event single-step Rayleigh–Schrödinger upper bound for the coupled OU moment change,
plus measurability and integrability of the Dirichlet dissipation term on `E_state`. -/
theorem coupledOU_good_step_bound {N q s M k : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 128) (hM : 1 ≤ M) (hk : k < M)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {b : ℝ} (hb : 0 < b)
    (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T δ R M_4 : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR1 : 1 ≤ R)
    (hstep_small : 2 * Real.sqrt (T / (M : ℝ)) * R ≤ δ / 8)
    (hM4 : ∫ g, ‖goeScaledMatrix N g‖ ^ 4 ∂gaussianMatrixMeasure N ≤ M_4) :
    let h := T / (M : ℝ)
    let μ := coupledOUMeasure S₀ M
    let p_tail := 2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ))))
    let E_state : Set (CoupledOUSpace N M) :=
      {ω | ‖coupledOUH T M k ω‖ ≤ R ∧ ‖coupledOUW T M k ω‖ ≤ R ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUH T M k ω) j|) ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) j|)}
    let E_good : Set (CoupledOUSpace N M) :=
      E_state ∩ {ω | ‖goeScaledMatrix N (ω.2.2 ⟨k, hk⟩)‖ ≤ R}
    let D_k : CoupledOUSpace N M → ℝ := fun ω ↦
      let lam := realSortedEigenvalues (coupledOUH T M k ω)
      let mu := realSortedEigenvalues (coupledOUW T M k ω)
      let w := fun i ↦ lam i - mu i
      (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
        (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) * dysonDirichletForm N lam mu (fun i ↦ w i ^ q)
    MeasurableSet E_state ∧ MeasurableSet E_good ∧ IntegrableOn D_k E_state μ ∧
    ∫ ω in E_good,
      (dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
          realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
        dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) i)) ∂μ ≤
      -h * ∫ ω in E_state, D_k ω ∂μ +
      h * (128 * (N : ℝ) ^ s * (2 * R) ^ 128 * (h / 4 + p_tail / 2) +
        128 * (N : ℝ) ^ s * (2 * R) ^ 127 *
          (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ + 80 * h * R ^ 4 / δ ^ 3) +
        2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2)) := by
  intro h μ p_tail E_state E_good D_k
  have hh0 : 0 < h := div_pos hT0 (Nat.cast_pos.mpr hM)
  have hh1 : h ≤ 1 := (div_le_one (Nat.cast_pos.mpr hM)).mpr (hT1.trans (by exact_mod_cast hM))
  obtain ⟨hΦk_int, _⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀ hT0.le hM hk.le
  obtain ⟨hΦs_int, _⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀ hT0.le hM hk
  let X : CoupledOUSpace N M → Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ :=
    fun ω ↦ (coupledOUH T M k ω, coupledOUW T M k ω)
  let Y : CoupledOUSpace N M → (Fin N × Fin N → ℝ) := fun ω ↦ ω.2.2 ⟨k, hk⟩
  have hXm : Measurable X := (measurable_coupledOUH T M k).prodMk (measurable_coupledOUW T M k)
  have hYm : Measurable Y :=
    (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)
  let S_one : Set (Matrix (Fin N) (Fin N) ℝ) :=
    {A | A.IsHermitian} ∩ {A | ‖A‖ ≤ R} ∩
      ({A | ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ})ᶜ
  have hS_one_m : MeasurableSet S_one := ((measurableSet_isHermitian N).inter
    (measurableSet_le continuous_norm.measurable measurable_const)).inter
    (measurableSet_min_gap_lt N δ).compl
  let S_state := S_one ×ˢ S_one
  have hS_state_m : MeasurableSet S_state := hS_one_m.prod hS_one_m
  have hE_state_eq : E_state = X ⁻¹' S_state := by
    ext ω; simp only [E_state, X, S_state, S_one, Set.mem_preimage, Set.mem_prod,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt,
      isHermitian_coupledOUH, isHermitian_coupledOUW, true_and]; tauto
  have hE_state_m : MeasurableSet E_state := hE_state_eq ▸ hS_state_m.preimage hXm
  let S_G : Set (Fin N × Fin N → ℝ) := {g | ‖goeScaledMatrix N g‖ ≤ R}
  have hS_Gm : MeasurableSet S_G :=
    measurableSet_le (continuous_norm.measurable.comp (measurable_goeScaledMatrix N))
      measurable_const
  have hE_good_m : MeasurableSet E_good := hE_state_m.inter (hS_Gm.preimage hYm)
  let D_fn : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ → ℝ := fun p ↦
    let lam := realSortedEigenvalues p.1; let mu := realSortedEigenvalues p.2
    let w := fun i ↦ lam i - mu i
    (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
      (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) * dysonDirichletForm N lam mu (fun i ↦ w i ^ q)
  have hD_fn_m : Measurable D_fn := by
    have hlam (i : Fin N) : Measurable (fun p : Matrix (Fin N) (Fin N) ℝ ×
        Matrix (Fin N) (Fin N) ℝ ↦ realSortedEigenvalues p.1 i) :=
      (measurable_pi_apply i).comp ((measurable_realSortedEigenvalues N).comp measurable_fst)
    have hmu (i : Fin N) : Measurable (fun p : Matrix (Fin N) (Fin N) ℝ ×
        Matrix (Fin N) (Fin N) ℝ ↦ realSortedEigenvalues p.2 i) :=
      (measurable_pi_apply i).comp ((measurable_realSortedEigenvalues N).comp measurable_snd)
    have hdir : Measurable (fun p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ↦
        dysonDirichletForm N (realSortedEigenvalues p.1) (realSortedEigenvalues p.2)
          (fun i ↦ (realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i) ^ q)) := by
      simp_rw [dysonDirichletForm_def]
      exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        ((((hlam i).sub (hmu i)).pow_const q).sub (((hlam j).sub (hmu j)).pow_const q) |>.pow_const
          2).div (((hlam i).sub (hlam j)).mul ((hmu i).sub (hmu j)))).const_mul _
    exact (measurable_const.mul ((Finset.measurable_sum _ fun i _ ↦
      ((hlam i).sub (hmu i)).pow_const (2 * q)).pow_const (s - 1))).mul hdir
  have hD_fn_int : Integrable (S_state.indicator D_fn) (μ.map X) := by
    let C_D : ℝ := (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
      ((N : ℝ) * (2 * R) ^ (2 * q)) ^ (s - 1) *
      ((1 / (2 * (N : ℝ))) * (N : ℝ) ^ 2 * ((2 * (2 * R) ^ q) ^ 2 / δ ^ 2))
    refine (integrable_const C_D).mono' (hD_fn_m.indicator hS_state_m).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hcoeff_nn : 0 ≤ 2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    by_cases hp : p ∈ S_state
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
      rcases hp with ⟨⟨⟨hHh, hHR⟩, hgapH⟩, ⟨⟨hWh, hWR⟩, hgapW⟩⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hgapH hgapW
      have hw (i : Fin N) : |realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i| ≤ 2 * R :=
        (abs_sub _ _).trans ((add_le_add ((abs_realSortedEigenvalues_le_norm hHh i).trans hHR)
          ((abs_realSortedEigenvalues_le_norm hWh i).trans hWR)).trans_eq (by ring))
      have hSq_nn : 0 ≤ ∑ i : Fin N,
          (realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i) ^ (2 * q) :=
        Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
      have hSq : ∑ i : Fin N, (realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i) ^ (2 * q)
          ≤ (N : ℝ) * (2 * R) ^ (2 * q) := by
        calc ∑ i : Fin N, (realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i) ^ (2 * q)
            ≤ ∑ _i : Fin N, (2 * R) ^ (2 * q) := Finset.sum_le_sum fun i _ ↦ by
                rw [pow_mul, ← sq_abs, ← pow_mul]
                exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
          _ = (N : ℝ) * (2 * R) ^ (2 * q) := by simp
      have hdir_abs : |dysonDirichletForm N (realSortedEigenvalues p.1) (realSortedEigenvalues p.2)
          (fun i ↦ (realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i) ^ q)| ≤
          (1 / (2 * (N : ℝ))) * (N : ℝ) ^ 2 * ((2 * (2 * R) ^ q) ^ 2 / δ ^ 2) := by
        rw [dysonDirichletForm_def, abs_mul, abs_of_nonneg (by positivity)]
        let gij (i j : Fin N) : ℝ :=
          ((realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i) ^ q -
            (realSortedEigenvalues p.1 j - realSortedEigenvalues p.2 j) ^ q) ^ 2 /
          ((realSortedEigenvalues p.1 i - realSortedEigenvalues p.1 j) *
            (realSortedEigenvalues p.2 i - realSortedEigenvalues p.2 j))
        have hterm (i j : Fin N) : |gij i j| ≤ (2 * (2 * R) ^ q) ^ 2 / δ ^ 2 := by
          dsimp only [gij]; by_cases hij : i = j
          · subst hij; simp only [sub_self, zero_pow two_ne_zero, zero_div, abs_zero]; positivity
          · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hnum : ((realSortedEigenvalues p.1 i - realSortedEigenvalues p.2 i) ^ q -
                (realSortedEigenvalues p.1 j - realSortedEigenvalues p.2 j) ^ q) ^ 2 ≤
                (2 * (2 * R) ^ q) ^ 2 := by
              rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
              rw [abs_pow, abs_pow]
              linarith [pow_le_pow_left₀ (abs_nonneg _) (hw i) q,
                pow_le_pow_left₀ (abs_nonneg _) (hw j) q]
            exact div_le_div₀ (by positivity) hnum (by positivity)
              (by rw [sq]; exact mul_le_mul (hgapH i j hij) (hgapW i j hij) hδ0.le (abs_nonneg _))
        have hsum : |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, gij i j| ≤
            (N : ℝ) ^ 2 * ((2 * (2 * R) ^ q) ^ 2 / δ ^ 2) := by
          calc |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, gij i j|
              ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, |gij i j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, ((2 * (2 * R) ^ q) ^ 2 / δ ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
            _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ((2 * (2 * R) ^ q) ^ 2 / δ ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.erase_subset i Finset.univ) (fun _ _ _ ↦ by positivity)
            _ = (N : ℝ) ^ 2 * ((2 * (2 * R) ^ q) ^ 2 / δ ^ 2) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      dsimp only [D_fn, C_D]
      rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nn, abs_of_nonneg (pow_nonneg hSq_nn _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSq_nn hSq _) hcoeff_nn)
        hdir_abs (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hp, norm_zero]; dsimp only [C_D]; positivity
  have hD_k_int : IntegrableOn D_k E_state μ := by
    rw [← integrable_indicator_iff hE_state_m]
    have hcomp : E_state.indicator D_k = (S_state.indicator D_fn) ∘ X := by
      funext ω; rw [hE_state_eq]
      by_cases hω : X ω ∈ S_state
      · rw [Set.indicator_of_mem (show ω ∈ X ⁻¹' S_state from hω), Function.comp_apply,
          Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem (show ω ∉ X ⁻¹' S_state from hω), Function.comp_apply,
          Set.indicator_of_notMem hω]
    rw [hcomp]
    exact (integrable_map_measure hD_fn_int.aestronglyMeasurable hXm.aemeasurable).mp hD_fn_int
  refine ⟨hE_state_m, hE_good_m, hD_k_int, ?_⟩
  have hD_int_eq : ∫ p, S_state.indicator D_fn p ∂(μ.map X) = ∫ ω in E_state, D_k ω ∂μ := by
    rw [integral_map hXm.aemeasurable hD_fn_int.aestronglyMeasurable,
      ← integral_indicator hE_state_m]
    congr 1; funext ω; rw [hE_state_eq]
    by_cases hω : X ω ∈ S_state
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ X ⁻¹' S_state from hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (show ω ∉ X ⁻¹' S_state from hω)]
  let α := Real.exp (-h / 2); let β := Real.sqrt (1 - Real.exp (-h))
  let step : Matrix (Fin N) (Fin N) ℝ → (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun A g ↦ α • A + β • (measurableEigenbasis A * goeScaledMatrix N g * (measurableEigenbasis A)ᵀ)
  let F : (Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) × (Fin N × Fin N → ℝ) → ℝ :=
    (S_state ×ˢ S_G).indicator fun p ↦
      dysonMomentPow q s (fun i ↦
        realSortedEigenvalues (step p.1.1 p.2) i - realSortedEigenvalues (step p.1.2 p.2) i) -
      dysonMomentPow q s (fun i ↦ realSortedEigenvalues p.1.1 i - realSortedEigenvalues p.1.2 i)
  have hF_comp : ∀ ω, E_good.indicator (fun ω ↦
      dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
          realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
        dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) i)) ω = F (X ω, Y ω) := fun ω ↦ by
    have hmem : ω ∈ E_good ↔ (X ω, Y ω) ∈ S_state ×ˢ S_G := by
      simp [E_good, hE_state_eq, S_G, Y]
    by_cases hω : ω ∈ E_good
    · dsimp only [F]
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hmem.mp hω)]
      dsimp only [step, X, Y, α, β]; rw [coupledOUH_succ T hk ω, coupledOUW_succ T hk ω]
    · dsimp only [F]
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hmem.mpr hω)]
  have hstep_m : Measurable (fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
      step p.1 p.2) := by
    have hU : Measurable fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
        measurableEigenbasis p.1 := (measurable_measurableEigenbasis N).comp measurable_fst
    have hUT : Measurable fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
        (measurableEigenbasis p.1)ᵀ := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hU)
    have hG : Measurable fun p : Matrix (Fin N) (Fin N) ℝ × (Fin N × Fin N → ℝ) ↦
        goeScaledMatrix N p.2 := (measurable_goeScaledMatrix N).comp measurable_snd
    exact (measurable_fst.const_smul α).add (((hU.mul hG).mul hUT).const_smul β)
  have hFm : Measurable F := ((measurable_dysonMomentPow_pair N q s).comp
    ((hstep_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (hstep_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))) |>.sub
    ((measurable_dysonMomentPow_pair N q s).comp measurable_fst)).indicator
      (hS_state_m.prod hS_Gm)
  have hpair_law : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (gaussianMatrixMeasure N) := by
    have h1 := (indepFun_coupledOU_step S₀ T hk).map_prod_eq_prod_map_map
      hXm.aemeasurable hYm.aemeasurable
    rwa [coupledOU_inc_law S₀ hk] at h1
  have hF_int : Integrable F ((μ.map X).prod (gaussianMatrixMeasure N)) := by
    rw [← hpair_law]
    exact (integrable_map_measure hFm.aestronglyMeasurable (hXm.prodMk hYm).aemeasurable).mpr
      ((hΦs_int.sub hΦk_int).indicator hE_good_m |>.congr (.of_forall hF_comp))
  have hstep1 : ∫ ω in E_good, (dysonMomentPow q s (fun i ↦
        realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
          realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
      dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
        realSortedEigenvalues (coupledOUW T M k ω) i)) ∂μ =
      ∫ x, (∫ g, F (x, g) ∂gaussianMatrixMeasure N) ∂(μ.map X) := by
    rw [← integral_indicator hE_good_m, integral_congr_ae (.of_forall hF_comp),
      ← integral_map (hXm.prodMk hYm).aemeasurable hFm.aestronglyMeasurable, hpair_law,
      integral_prod F hF_int]
  rw [hstep1]
  let c_in : ℝ :=
    128 * (N : ℝ) ^ s * (2 * R) ^ 128 * (h / 4 + p_tail / 2) +
    128 * (N : ℝ) ^ s * (2 * R) ^ 127 *
      (2 * h / δ + 4 * Real.sqrt M_4 * Real.sqrt p_tail / δ + 80 * h * R ^ 4 / δ ^ 3) +
    2 * (2 : ℝ) ^ 256 * (N : ℝ) ^ s * (2 * R) ^ 126 * (64 * h * R ^ 4 / δ ^ 2)
  have htail_le : (gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖} ≤ p_tail :=
    (coupledOU_l2_opNorm_tails hN hb hS₀ hT0.le hM hk.le (R := R) (by positivity)).2.2
  have hpt_x (x : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ) :
      ∫ g, F (x, g) ∂gaussianMatrixMeasure N ≤ -h * S_state.indicator D_fn x + h * c_in := by
    by_cases hx : x ∈ S_state
    · rw [Set.indicator_of_mem hx]
      have hinner_eq : ∫ g, F (x, g) ∂gaussianMatrixMeasure N =
          ∫ g in S_G, (dysonMomentPow q s (fun i ↦
            realSortedEigenvalues (step x.1 g) i - realSortedEigenvalues (step x.2 g) i) -
            dysonMomentPow q s (fun i ↦
              realSortedEigenvalues x.1 i - realSortedEigenvalues x.2 i))
            ∂gaussianMatrixMeasure N := by
        rw [← integral_indicator hS_Gm]; congr 1; funext g
        by_cases hg : g ∈ S_G
        · dsimp only [F]
          rw [Set.indicator_of_mem hg, Set.indicator_of_mem (Set.mem_prod.mpr ⟨hx, hg⟩)]
        · dsimp only [F]
          rw [Set.indicator_of_notMem hg,
            Set.indicator_of_notMem fun h' ↦ hg (Set.mem_prod.mp h').2]
      rw [hinner_eq]
      have hgapH := hx.1.2; have hgapW := hx.2.2
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hgapH hgapW
      have hinner := ou_step_inner_integral_le hN hq hs hqs hx.1.1.1 hx.2.1.1
        hh0 hh1 hδ0 hδ1 hR1 hstep_small hx.1.1.2 hx.2.1.2 hgapH hgapW hM4
      refine hinner.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hh0.le))
      dsimp only [c_in]
      have hsq := Real.sqrt_le_sqrt htail_le
      have h1 : (gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖} / 2 ≤
          p_tail / 2 := by linarith
      have h2 : 4 * Real.sqrt M_4 *
          Real.sqrt ((gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖}) / δ ≤
          4 * Real.sqrt M_4 * Real.sqrt p_tail / δ := by gcongr
      gcongr
    · rw [Set.indicator_of_notMem hx, mul_zero, zero_add]
      have hzero : ∀ g, F (x, g) = 0 := fun g ↦ by
        dsimp only [F]
        have hnot : (x, g) ∉ S_state ×ˢ S_G := fun h' ↦ hx (Set.mem_prod.mp h').1
        exact Set.indicator_of_notMem hnot _
      simp_rw [hzero, integral_zero]
      have hp_nn : 0 ≤ p_tail := by positivity
      have hc_nn : 0 ≤ c_in := by dsimp only [c_in]; positivity
      exact mul_nonneg hh0.le hc_nn
  calc ∫ x, (∫ g, F (x, g) ∂gaussianMatrixMeasure N) ∂(μ.map X)
      ≤ ∫ x, (-h * S_state.indicator D_fn x + h * c_in) ∂(μ.map X) :=
        integral_mono hF_int.integral_prod_left
          ((hD_fn_int.const_mul (-h)).add (integrable_const (h * c_in))) hpt_x
    _ = -h * (∫ x, S_state.indicator D_fn x ∂(μ.map X)) + h * c_in := by
        rw [integral_add (hD_fn_int.const_mul (-h)) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ = -h * (∫ ω in E_state, D_k ω ∂μ) + h * c_in := by rw [hD_int_eq]

/-- Complementary bad-event single-step upper bound for the coupled OU moment change using
Weyl stability on the small-gap band and Cauchy–Schwarz on the operator-norm tail. -/
theorem coupledOU_bad_step_bounds {N q s M k : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqs : 2 * q * s = 128) (hM : 1 ≤ M) (hk : k < M)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {b : ℝ} (hb : 0 < b)
    (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T δ R M_256 C_rep : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1)
    (hR1 : 1 ≤ R)
    (hMomH : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256 ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ M_256)
    (hMomW : ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N ≤ M_256)
    (hRepH : (coupledOUMeasure S₀ M).real {ω | ∃ i j : Fin N, i ≠ j ∧
      |realSortedEigenvalues (coupledOUH T M k ω) i -
        realSortedEigenvalues (coupledOUH T M k ω) j| < δ} ≤ C_rep * δ ^ 2)
    (hRepW : (coupledOUMeasure S₀ M).real {ω | ∃ i j : Fin N, i ≠ j ∧
      |realSortedEigenvalues (coupledOUW T M k ω) i -
        realSortedEigenvalues (coupledOUW T M k ω) j| < δ} ≤ C_rep * δ ^ 2) :
    let h := T / (M : ℝ)
    let μ := coupledOUMeasure S₀ M
    let p_tail := 2 * (N : ℝ) ^ 2 * Real.exp (-R ^ 2 / (2 * (N : ℝ) ^ 2 * max b (2 / (N : ℝ))))
    let E_good : Set (CoupledOUSpace N M) :=
      {ω | ‖coupledOUH T M k ω‖ ≤ R ∧ ‖coupledOUW T M k ω‖ ≤ R ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUH T M k ω) j|) ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) j|)} ∩
      {ω | ‖goeScaledMatrix N (ω.2.2 ⟨k, hk⟩)‖ ≤ R}
    ∫ ω in E_goodᶜ,
      (dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
          realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
        dysonMomentPow q s (fun i ↦ realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) i)) ∂μ ≤
      128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ s * R ^ 128 * Real.sqrt h * (2 * C_rep * δ ^ 2) +
      Real.sqrt (2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256) * Real.sqrt (3 * p_tail) := by
  intro h μ p_tail E_good
  have hh0 : 0 < h := div_pos hT0 (Nat.cast_pos.mpr hM)
  have hh1 : h ≤ 1 := (div_le_one (Nat.cast_pos.mpr hM)).mpr (hT1.trans (by exact_mod_cast hM))
  let Φk : CoupledOUSpace N M → ℝ := fun ω ↦ dysonMomentPow q s (fun i ↦
    realSortedEigenvalues (coupledOUH T M k ω) i - realSortedEigenvalues (coupledOUW T M k ω) i)
  let Φs : CoupledOUSpace N M → ℝ := fun ω ↦ dysonMomentPow q s (fun i ↦
    realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
      realSortedEigenvalues (coupledOUW T M (k + 1) ω) i)
  obtain ⟨hΦk_int, _⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀ hT0.le hM hk.le
  obtain ⟨hΦs_int, hΦs2_int⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀ hT0.le hM hk
  let Y : CoupledOUSpace N M → (Fin N × Fin N → ℝ) := fun ω ↦ ω.2.2 ⟨k, hk⟩
  have hYm : Measurable Y :=
    (measurable_pi_apply (⟨k, hk⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)
  let E_norm : Set (CoupledOUSpace N M) :=
    {ω | ‖coupledOUH T M k ω‖ ≤ R} ∩ {ω | ‖coupledOUW T M k ω‖ ≤ R} ∩
      {ω | ‖goeScaledMatrix N (Y ω)‖ ≤ R}
  have hE_norm_m : MeasurableSet E_norm :=
    ((measurableSet_le (continuous_norm.measurable.comp (measurable_coupledOUH T M k))
        measurable_const).inter
      (measurableSet_le (continuous_norm.measurable.comp (measurable_coupledOUW T M k))
        measurable_const)).inter
      (measurableSet_le (continuous_norm.measurable.comp
        ((measurable_goeScaledMatrix N).comp hYm)) measurable_const)
  have hE_good_m : MeasurableSet E_good := by
    have hgap (X : CoupledOUSpace N M → Matrix (Fin N) (Fin N) ℝ) (hX : Measurable X) :
        MeasurableSet {ω | ∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (X ω) i -
          realSortedEigenvalues (X ω) j|} := by
      have heq : {ω | ∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (X ω) i -
          realSortedEigenvalues (X ω) j|} =
          (X ⁻¹' {A | ∃ i j : Fin N, i ≠ j ∧
            |realSortedEigenvalues A i - realSortedEigenvalues A j| < δ})ᶜ := by ext ω; simp
      rw [heq]; exact ((measurableSet_min_gap_lt N δ).preimage hX).compl
    have heq : E_good = E_norm ∩ {ω | ∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues
          (coupledOUH T M k ω) i - realSortedEigenvalues (coupledOUH T M k ω) j|} ∩
        {ω | ∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) j|} := by
      ext ω; simp only [E_good, E_norm, Y, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact (hE_norm_m.inter (hgap _ (measurable_coupledOUH T M k))).inter
      (hgap _ (measurable_coupledOUW T M k))
  have hgood_sub : E_good ⊆ E_norm := fun ω ⟨h1, h2⟩ ↦ ⟨⟨h1.1, h1.2.1⟩, h2⟩
  have hcompl_eq : E_goodᶜ = (E_norm \ E_good) ∪ E_normᶜ := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    by_cases hEn : ω ∈ E_norm
    · simp [hEn]
    · exact ⟨fun _ ↦ Or.inr hEn, fun _ hg ↦ hEn (hgood_sub hg)⟩
  have hdiff_int : Integrable (fun ω ↦ Φs ω - Φk ω) μ := hΦs_int.sub hΦk_int
  change ∫ ω in E_goodᶜ, (Φs ω - Φk ω) ∂μ ≤ _
  rw [hcompl_eq, setIntegral_union (disjoint_compl_right.mono_left Set.sdiff_subset)
    hE_norm_m.compl hdiff_int.integrableOn hdiff_int.integrableOn]
  refine add_le_add ?_ ?_
  · obtain ⟨⟨hα_pos, hα_le1⟩, ⟨h1mα_nn, h1mα_le, _⟩, ⟨hβ_nn, hβ_le⟩, _⟩ := exp_step_bounds hh0 hh1
    have hpt (ω : CoupledOUSpace N M) (hω : ω ∈ E_norm \ E_good) :
        Φs ω - Φk ω ≤ 128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ s * R ^ 128 * Real.sqrt h := by
      have hHR := hω.1.1.1; have hWR := hω.1.1.2; have hGR := hω.1.2
      have hβ1 : Real.sqrt (1 - Real.exp (-h)) ≤ 1 :=
        hβ_le.trans ((Real.sqrt_le_sqrt hh1).trans_eq Real.sqrt_one)
      have hstep_diff (A : Matrix (Fin N) (Fin N) ℝ) (hAR : ‖A‖ ≤ R) :
          ‖Real.exp (-h / 2) • A + Real.sqrt (1 - Real.exp (-h)) •
            (measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ) - A‖ ≤
            2 * Real.sqrt h * R := by
        have hsub : Real.exp (-h / 2) • A + Real.sqrt (1 - Real.exp (-h)) •
            (measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ) - A =
            (-(1 - Real.exp (-h / 2))) • A + Real.sqrt (1 - Real.exp (-h)) •
              (measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ) := by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hsub]
        have hh_sq : h ≤ Real.sqrt h := by
          have h1 := Real.sqrt_le_sqrt (by nlinarith : h ^ 2 ≤ h); rwa [Real.sqrt_sq hh0.le] at h1
        calc ‖_‖ ≤ ‖(-(1 - Real.exp (-h / 2))) • A‖ + ‖Real.sqrt (1 - Real.exp (-h)) •
                (measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ)‖ :=
              norm_add_le _ _
          _ = (1 - Real.exp (-h / 2)) * ‖A‖ + Real.sqrt (1 - Real.exp (-h)) *
                ‖measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h1mα_nn,
                Real.norm_of_nonneg hβ_nn]
          _ ≤ (h / 2) * R + Real.sqrt h * R := add_le_add
              (mul_le_mul h1mα_le hAR (norm_nonneg _) (by positivity))
              (mul_le_mul hβ_le ((l2_opNorm_conj_orthogonal
                (measurableEigenbasis_mem_orthogonalGroup A)).trans hGR) (norm_nonneg _)
                (by positivity))
          _ ≤ 2 * Real.sqrt h * R := by nlinarith
      have hstep_norm (A : Matrix (Fin N) (Fin N) ℝ) (hAR : ‖A‖ ≤ R) :
          ‖Real.exp (-h / 2) • A + Real.sqrt (1 - Real.exp (-h)) •
            (measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ)‖ ≤
            2 * R := by
        calc ‖_‖ ≤ ‖Real.exp (-h / 2) • A‖ + ‖Real.sqrt (1 - Real.exp (-h)) •
              (measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ)‖ :=
            norm_add_le _ _
          _ = Real.exp (-h / 2) * ‖A‖ + Real.sqrt (1 - Real.exp (-h)) *
              ‖measurableEigenbasis A * goeScaledMatrix N (Y ω) * (measurableEigenbasis A)ᵀ‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα_pos.le, Real.norm_of_nonneg hβ_nn]
          _ ≤ 1 * R + 1 * R := add_le_add (mul_le_mul hα_le1 hAR (norm_nonneg _) zero_le_one)
            (mul_le_mul hβ1 ((l2_opNorm_conj_orthogonal
              (measurableEigenbasis_mem_orthogonalGroup A)).trans hGR) (norm_nonneg _) zero_le_one)
          _ = 2 * R := by ring
      have hwk (i : Fin N) : |realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) i| ≤ 4 * R := by
        linarith [abs_sub (realSortedEigenvalues (coupledOUH T M k ω) i)
          (realSortedEigenvalues (coupledOUW T M k ω) i),
          (abs_realSortedEigenvalues_le_norm (isHermitian_coupledOUH T M k ω) i).trans hHR,
          (abs_realSortedEigenvalues_le_norm (isHermitian_coupledOUW T M k ω) i).trans hWR]
      have hws (i : Fin N) : |realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
          realSortedEigenvalues (coupledOUW T M (k + 1) ω) i| ≤ 4 * R := by
        have hHn : ‖coupledOUH T M (k + 1) ω‖ ≤ 2 * R := by
          rw [coupledOUH_succ T hk ω]; exact hstep_norm _ hHR
        have hWn : ‖coupledOUW T M (k + 1) ω‖ ≤ 2 * R := by
          rw [coupledOUW_succ T hk ω]; exact hstep_norm _ hWR
        linarith [abs_sub (realSortedEigenvalues (coupledOUH T M (k + 1) ω) i)
          (realSortedEigenvalues (coupledOUW T M (k + 1) ω) i),
          (abs_realSortedEigenvalues_le_norm (isHermitian_coupledOUH T M (k + 1) ω) i).trans hHn,
          (abs_realSortedEigenvalues_le_norm (isHermitian_coupledOUW T M (k + 1) ω) i).trans hWn]
      have hwdiff (i : Fin N) : |(realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
            realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
          (realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i)| ≤ 4 * Real.sqrt h * R := by
        have hHd : ‖coupledOUH T M (k + 1) ω - coupledOUH T M k ω‖ ≤ 2 * Real.sqrt h * R := by
          rw [coupledOUH_succ T hk ω]; exact hstep_diff _ hHR
        have hWd : ‖coupledOUW T M (k + 1) ω - coupledOUW T M k ω‖ ≤ 2 * Real.sqrt h * R := by
          rw [coupledOUW_succ T hk ω]; exact hstep_diff _ hWR
        have hre : (realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
            realSortedEigenvalues (coupledOUW T M (k + 1) ω) i) -
            (realSortedEigenvalues (coupledOUH T M k ω) i -
              realSortedEigenvalues (coupledOUW T M k ω) i) =
            (realSortedEigenvalues (coupledOUH T M (k + 1) ω) i -
              realSortedEigenvalues (coupledOUH T M k ω) i) -
            (realSortedEigenvalues (coupledOUW T M (k + 1) ω) i -
              realSortedEigenvalues (coupledOUW T M k ω) i) := by ring
        rw [hre]
        exact (abs_sub _ _).trans ((add_le_add
          ((abs_realSortedEigenvalues_sub_le_norm (isHermitian_coupledOUH T M (k + 1) ω)
            (isHermitian_coupledOUH T M k ω) i).trans hHd)
          ((abs_realSortedEigenvalues_sub_le_norm (isHermitian_coupledOUW T M (k + 1) ω)
            (isHermitian_coupledOUW T M k ω) i).trans hWd)).trans_eq (by ring))
      have hweyl := dysonMomentPow_weyl_diff_le hq hs hqs (by positivity : (0 : ℝ) ≤ 4 * R)
        (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt h * R) hwk hws hwdiff
      rw [max_eq_right (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))] at hweyl
      exact (le_abs_self _).trans (hweyl.trans_eq (by ring))
    have hprob_mid : μ.real (E_norm \ E_good) ≤ 2 * C_rep * δ ^ 2 := by
      have hsub : E_norm \ E_good ⊆
          {ω | ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUH T M k ω) j| < δ} ∪
          {ω | ∃ i j : Fin N, i ≠ j ∧ |realSortedEigenvalues (coupledOUW T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) j| < δ} := by
        intro ω ⟨hEn, hng⟩; by_contra hnone
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnone
        exact hng ⟨⟨hEn.1.1, hEn.1.2, hnone.1, hnone.2⟩, hEn.2⟩
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
    calc ∫ ω in E_norm \ E_good, (Φs ω - Φk ω) ∂μ
        ≤ ∫ _ω in E_norm \ E_good,
            (128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ s * R ^ 128 * Real.sqrt h) ∂μ :=
          setIntegral_mono_on hdiff_int.integrableOn (integrable_const _).integrableOn
            (hE_norm_m.diff hE_good_m) hpt
      _ = μ.real (E_norm \ E_good) *
            (128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ s * R ^ 128 * Real.sqrt h) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * C_rep * δ ^ 2) *
            (128 * (4 : ℝ) ^ 128 * (N : ℝ) ^ s * R ^ 128 * Real.sqrt h) :=
          mul_le_mul_of_nonneg_right hprob_mid (by positivity)
      _ = _ := by ring
  · have hle1 : ∫ ω in E_normᶜ, (Φs ω - Φk ω) ∂μ ≤ ∫ ω in E_normᶜ, Φs ω ∂μ :=
      setIntegral_mono_on hdiff_int.integrableOn hΦs_int.integrableOn hE_norm_m.compl
        fun ω _ ↦ by linarith [dysonMomentPow_nonneg q s (fun i ↦
          realSortedEigenvalues (coupledOUH T M k ω) i -
            realSortedEigenvalues (coupledOUW T M k ω) i)]
    have hcs := setIntegral_le_sqrt_mul_sqrt_real (μ := μ) hE_norm_m.compl hΦs_int hΦs2_int
    have hsq := dysonMomentPow_coupledOU_sq_integral_le hqs hb hS₀ hT0.le hM hk hMomH hMomW
    have hprob_c : μ.real E_normᶜ ≤ 3 * p_tail := by
      have hsub : E_normᶜ ⊆ {ω | R < ‖coupledOUH T M k ω‖} ∪ {ω | R < ‖coupledOUW T M k ω‖} ∪
          (Y ⁻¹' {g | R < ‖goeScaledMatrix N g‖}) := by
        intro ω hω; simp only [E_norm, Set.mem_compl_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, not_and_or, not_le] at hω
        rcases hω with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
      obtain ⟨htH, htW, htG⟩ :=
        coupledOU_l2_opNorm_tails hN hb hS₀ hT0.le hM hk.le (R := R) (by positivity)
      have hY_prob : μ.real (Y ⁻¹' {g | R < ‖goeScaledMatrix N g‖}) =
          (gaussianMatrixMeasure N).real {g | R < ‖goeScaledMatrix N g‖} := by
        have hGm : MeasurableSet {g | R < ‖goeScaledMatrix N g‖} :=
          measurableSet_lt measurable_const
            (continuous_norm.measurable.comp (measurable_goeScaledMatrix N))
        rw [measureReal_def, ← Measure.map_apply hYm hGm, coupledOU_inc_law S₀ hk, measureReal_def]
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        ((add_le_add (measureReal_union_le _ _) le_rfl).trans
          (by rw [hY_prob]; dsimp only [p_tail] at *; linarith)))
    exact hle1.trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hsq) (Real.sqrt_le_sqrt hprob_c)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Expectation-level Nash dissipation lower bound for the coupled OU Dirichlet term on the
regular state set `E_state`. -/
theorem coupledOU_nash_dissipation_lower {N M k m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m)
    (hm5 : m ≤ 5) (hM : 1 ≤ M) (hk : k < M)
    {S₀ : Matrix (Fin N) (Fin N) ℝ} {b : ℝ} (hb : 0 < b)
    (hS₀ : ∀ i j : Fin N, 0 ≤ S₀ i j ∧ S₀ i j ≤ b)
    {T C_gap ρ δ R M_256 p_bad Z_bd : ℝ} (hT0 : 0 < T) (hC : 0 < C_gap)
    (hρ0 : 0 < ρ) (hρC : ρ ≤ C_gap) (hδ0 : 0 < δ) (hM256 : 0 ≤ M_256)
    (hZ_bd : 0 < Z_bd)
    (hMomH : ∀ t ∈ Set.Icc 0 T,
      ∫ x, ‖symmRealMatrixOfCoords x‖ ^ 256 ∂gaussEnsembleMeasure (ouVarianceMatrix S₀ t) ≤ M_256)
    (hMomW : ∫ g, ‖goeScaledMatrix N g‖ ^ 256 ∂gaussianMatrixMeasure N ≤ M_256)
    (hRigH : ∀ t ∈ Set.Icc 0 T,
      (gaussEnsembleMeasure (ouVarianceMatrix S₀ t)).real
        {x | symmRealMatrixOfCoords x ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad)
    (hRigW : (gaussianMatrixMeasure N).real
      {g | goeScaledMatrix N g ∉ dysonRigidityEvent N C_gap ρ} ≤ p_bad)
    (hZ_le : ∫ ω, dysonMomentPow (2 ^ (m - 1)) (2 ^ (7 - m)) (fun i ↦
      realSortedEigenvalues (coupledOUH T M k ω) i -
        realSortedEigenvalues (coupledOUW T M k ω) i) ∂coupledOUMeasure S₀ M ≤ Z_bd)
    (hE_m : MeasurableSet {ω : CoupledOUSpace N M |
      ‖coupledOUH T M k ω‖ ≤ R ∧ ‖coupledOUW T M k ω‖ ≤ R ∧
      (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUH T M k ω) i -
        realSortedEigenvalues (coupledOUH T M k ω) j|) ∧
      (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i -
        realSortedEigenvalues (coupledOUW T M k ω) j|)})
    (hD_int : IntegrableOn (fun ω : CoupledOUSpace N M ↦
      let lam := realSortedEigenvalues (coupledOUH T M k ω)
      let mu := realSortedEigenvalues (coupledOUW T M k ω)
      let w := fun i ↦ lam i - mu i
      (2 * ((2 ^ (6 - m) : ℕ) : ℝ) * (2 * ((2 ^ m : ℕ) : ℝ) - 1) / ((2 ^ m : ℕ) : ℝ)) *
        (∑ i : Fin N, w i ^ (2 * 2 ^ m)) ^ (2 ^ (6 - m) - 1) *
        dysonDirichletForm N lam mu (fun i ↦ w i ^ 2 ^ m))
      {ω | ‖coupledOUH T M k ω‖ ≤ R ∧ ‖coupledOUW T M k ω‖ ≤ R ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUH T M k ω) j|) ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) j|)} (coupledOUMeasure S₀ M)) :
    let μ := coupledOUMeasure S₀ M
    let q : ℕ := 2 ^ m; let s : ℕ := 2 ^ (6 - m); let α := 1 / (3 * (s : ℝ))
    let κ := (s : ℝ) * dysonKappaConst C_gap * ρ ^ (-(1 : ℝ) / 2)
    let γ := (s : ℝ) * dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) / Z_bd ^ α
    let B := (2 / (N : ℝ)) ^ s * Z_bd + (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad)
    let Φk := fun ω : CoupledOUSpace N M ↦ dysonMomentPow q s (fun i ↦
      realSortedEigenvalues (coupledOUH T M k ω) i - realSortedEigenvalues (coupledOUW T M k ω) i)
    let E_state : Set (CoupledOUSpace N M) :=
      {ω | ‖coupledOUH T M k ω‖ ≤ R ∧ ‖coupledOUW T M k ω‖ ≤ R ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUH T M k ω) i -
          realSortedEigenvalues (coupledOUH T M k ω) j|) ∧
        (∀ i j : Fin N, i ≠ j → δ ≤ |realSortedEigenvalues (coupledOUW T M k ω) i -
          realSortedEigenvalues (coupledOUW T M k ω) j|)}
    let u := max 0 ((∫ ω, Φk ω ∂μ) - B)
    min (κ * u) (γ * u ^ (1 + α)) - (1 + α) * κ * (∫ ω in E_stateᶜ, Φk ω ∂μ) ≤
      ∫ ω in E_state,
        (let lam := realSortedEigenvalues (coupledOUH T M k ω)
         let mu := realSortedEigenvalues (coupledOUW T M k ω)
         let w := fun i ↦ lam i - mu i
         (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
           (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
           dysonDirichletForm N lam mu (fun i ↦ w i ^ q)) ∂μ := by
  intro μ q s α κ γ B Φk E_state u
  have hqs : 2 * q * s = 128 := by
    dsimp only [q, s]; rw [mul_assoc, ← pow_add, show m + (6 - m) = 6 by omega]; norm_num
  have hqs_prev : 2 * 2 ^ (m - 1) * 2 ^ (7 - m) = 128 := by
    rw [mul_assoc, ← pow_add, show m - 1 + (7 - m) = 6 by omega]; norm_num
  have hq2 : q = 2 * 2 ^ (m - 1) := by
    dsimp only [q]; rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hs2 : 2 ^ (7 - m) = 2 * s := by
    dsimp only [s]; rw [← pow_succ', show 6 - m + 1 = 7 - m by omega]
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hs32 : s ≤ 32 := by
    dsimp only [s]; exact (Nat.pow_le_pow_right (by norm_num) (by omega : 6 - m ≤ 5)).trans_eq
      (by norm_num)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hκ_pos : 0 < κ := by
    dsimp only [κ]; have := dysonKappaConst_pos hC; positivity
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; have := dysonGammaConst_pos hC; positivity
  let Z : CoupledOUSpace N M → ℝ := fun ω ↦ dysonMomentPow (2 ^ (m - 1)) (2 ^ (7 - m)) (fun i ↦
    realSortedEigenvalues (coupledOUH T M k ω) i - realSortedEigenvalues (coupledOUW T M k ω) i)
  obtain ⟨hΦk_int, hΦk2_int⟩ := dysonMomentPow_coupledOU_integrable hqs hb hS₀ hT0.le hM hk.le
  obtain ⟨hZ_int, _⟩ := dysonMomentPow_coupledOU_integrable hqs_prev hb hS₀ hT0.le hM hk.le
  have hΦm : Measurable Φk := (measurable_dysonMomentPow_pair N q s).comp
    ((measurable_coupledOUH T M k).prodMk (measurable_coupledOUW T M k))
  have hZm : Measurable Z := (measurable_dysonMomentPow_pair N _ _).comp
    ((measurable_coupledOUH T M k).prodMk (measurable_coupledOUW T M k))
  let G_rig : Set (CoupledOUSpace N M) :=
    (coupledOUH T M k ⁻¹' dysonRigidityEvent N C_gap ρ) ∩
    (coupledOUW T M k ⁻¹' dysonRigidityEvent N C_gap ρ)
  have hGm : MeasurableSet G_rig :=
    ((measurableSet_dysonRigidityEvent N C_gap ρ).preimage (measurable_coupledOUH T M k)).inter
      ((measurableSet_dysonRigidityEvent N C_gap ρ).preimage (measurable_coupledOUW T M k))
  let Y : CoupledOUSpace N M → ℝ :=
    (G_rig ∩ E_state).indicator fun ω ↦ max 0 (Φk ω - (2 / (N : ℝ)) ^ s * Z ω)
  have hYm : Measurable Y :=
    (measurable_const.max (hΦm.sub (measurable_const.mul hZm))).indicator (hGm.inter hE_m)
  have hY_nn (ω : CoupledOUSpace N M) : 0 ≤ Y ω := by
    dsimp only [Y]; by_cases hω : ω ∈ G_rig ∩ E_state
    · rw [Set.indicator_of_mem hω]; exact le_max_left _ _
    · rw [Set.indicator_of_notMem hω]
  have hY_le_Φ (ω : CoupledOUSpace N M) : Y ω ≤ Φk ω := by
    dsimp only [Y]; by_cases hω : ω ∈ G_rig ∩ E_state
    · rw [Set.indicator_of_mem hω]
      exact max_le (dysonMomentPow_nonneg _ _ _)
        (sub_le_self _ (mul_nonneg (by positivity) (dysonMomentPow_nonneg _ _ _)))
    · rw [Set.indicator_of_notMem hω]; exact dysonMomentPow_nonneg _ _ _
  have hY_int : Integrable Y μ := hΦk_int.mono' hYm.aestronglyMeasurable
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hY_nn ω)]; exact hY_le_Φ ω)
  have hYZ (ω : CoupledOUSpace N M) (h0 : Z ω = 0) : Y ω = 0 := by
    have hΦ0 : Φk ω ≤ 0 := by
      calc Φk ω ≤ Z ω := by
            dsimp only [Φk, Z]; rw [hq2, hs2]; exact dysonMomentPow_le_prev _
        _ = 0 := h0
    exact le_antisymm ((hY_le_Φ ω).trans hΦ0) (hY_nn ω)
  let κ₀ : ℝ := (s : ℝ) * (edgeNashConst C_gap / 2) * ρ ^ (-(1 : ℝ) / 2)
  let γ₀ : ℝ := (s : ℝ) * (edgeNashConst C_gap / 4) * (N : ℝ) ^ ((1 : ℝ) / 3)
  have hκ₀ : 0 < κ₀ := by dsimp only [κ₀]; have := edgeNashConst_pos hC; positivity
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀]; have := edgeNashConst_pos hC; positivity
  obtain ⟨hg_int, hE_nash⟩ := expectation_min_nash_lower hYm hZm hY_nn
    (fun ω ↦ dysonMomentPow_nonneg _ _ _) hYZ hY_int hZ_int hκ₀ hγ₀ hα_pos hZ_bd hZ_le
  let g : CoupledOUSpace N M → ℝ := fun ω ↦ min (κ₀ * Y ω) (γ₀ * (Y ω) ^ (1 + α) / (Z ω) ^ α)
  have hpt_D (ω : CoupledOUSpace N M) (hωE : ω ∈ E_state) :
      g ω ≤ (let lam := realSortedEigenvalues (coupledOUH T M k ω)
             let mu := realSortedEigenvalues (coupledOUW T M k ω)
             let w := fun i ↦ lam i - mu i
             (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
               (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
               dysonDirichletForm N lam mu (fun i ↦ w i ^ q)) := by
    set lam := realSortedEigenvalues (coupledOUH T M k ω)
    set mu := realSortedEigenvalues (coupledOUW T M k ω)
    set w : Fin N → ℝ := fun i ↦ lam i - mu i
    have hstrictH : StrictAnti lam := fun i j hij ↦
      lt_of_le_of_ne (realSortedEigenvalues_antitone _ hij.le) fun heq ↦ by
        have hgap : δ ≤ |lam i - lam j| := hωE.2.2.1 i j hij.ne
        rw [← heq, sub_self, abs_zero] at hgap; linarith
    have hstrictW : StrictAnti mu := fun i j hij ↦
      lt_of_le_of_ne (realSortedEigenvalues_antitone _ hij.le) fun heq ↦ by
        have hgap : δ ≤ |mu i - mu j| := hωE.2.2.2 i j hij.ne
        rw [← heq, sub_self, abs_zero] at hgap; linarith
    have hdir_nn : 0 ≤ dysonDirichletForm N lam mu (fun i ↦ w i ^ q) := by
      rw [dysonDirichletForm_def]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j hj ↦ div_nonneg (sq_nonneg _) ?_)
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (mul_pos (sub_pos.mpr (hstrictH hlt)) (sub_pos.mpr (hstrictW hlt))).le
      · exact (mul_pos_of_neg_of_neg (sub_neg.mpr (hstrictH hgt)) (sub_neg.mpr (hstrictW hgt))).le
    have hSq_nn : 0 ≤ ∑ i : Fin N, w i ^ (2 * q) :=
      Finset.sum_nonneg fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
    have hcoeff_ge : 2 * (s : ℝ) ≤ 2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by dsimp only [q]; exact Nat.one_le_two_pow)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
    by_cases hωG : ω ∈ G_rig
    · have hmem : ω ∈ G_rig ∩ E_state := ⟨hωG, hωE⟩
      have hYeq : Y ω = max 0 (Φk ω - (2 / (N : ℝ)) ^ s * Z ω) := Set.indicator_of_mem hmem _
      let S_q : ℝ := ∑ i : Fin N, w i ^ (2 * q)
      let S_p : ℝ := ∑ i : Fin N, |w i ^ q|
      have hSq_eq : ∑ i : Fin N, (w i ^ q) ^ 2 = S_q :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
      have hSp_eq : S_p = ∑ i : Fin N, w i ^ (2 * 2 ^ (m - 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hq2, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
      have hΦ_eq : Φk ω = S_q ^ s := dysonMomentPow_def q s w
      have hZ_eq : Z ω = S_p ^ (2 * s) := by
        dsimp only [Z]; rw [dysonMomentPow_def, hs2, hSp_eq]
      by_cases hcase : S_q ≤ (2 / (N : ℝ)) * S_p ^ 2
      · have hY0 : Y ω = 0 := by
          rw [hYeq, hΦ_eq, hZ_eq, show S_p ^ (2 * s) = (S_p ^ 2) ^ s by rw [pow_mul],
            ← mul_pow]
          exact max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hSq_nn hcase s))
        have hg0 : g ω = 0 := by
          dsimp only [g]; rw [hY0, mul_zero, Real.zero_rpow (by linarith), mul_zero, zero_div,
            min_self]
        rw [hg0]
        exact mul_nonneg (mul_nonneg (le_trans (by positivity) hcoeff_ge)
          (pow_nonneg hSq_nn _)) hdir_nn
      · push Not at hcase
        have hnash := universal_edge_nash_inequality_general hN hC hρ0 hρC
          (Or.inr ⟨hstrictH, hstrictW⟩) (mem_dysonRigidityEvent.mp hωG.1)
          (mem_dysonRigidityEvent.mp hωG.2) (fun i ↦ w i ^ q)
        rw [hSq_eq] at hnash
        set X : ℝ := max 0 (S_q - S_p ^ 2 / (N : ℝ))
        have hX_ge : S_q / 2 ≤ X := le_trans (by
          have : S_p ^ 2 / (N : ℝ) = (1 / 2) * ((2 / (N : ℝ)) * S_p ^ 2) := by ring
          linarith) (le_max_right _ _)
        have hY_le_Sq : Y ω ≤ S_q ^ s := by rw [← hΦ_eq]; exact hY_le_Φ ω
        have hSq_pos : 0 < S_q := lt_of_le_of_lt (by positivity) hcase
        have hstep1 : 2 * (s : ℝ) * S_q ^ (s - 1) * ((edgeNashConst C_gap / 2) *
            min (ρ ^ (-(1 : ℝ) / 2) * X)
              ((N : ℝ) ^ ((1 : ℝ) / 3) * X ^ ((4 : ℝ) / 3) / S_p ^ ((2 : ℝ) / 3))) ≤
            (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) * S_q ^ (s - 1) *
              dysonDirichletForm N lam mu (fun i ↦ w i ^ q) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff_ge (pow_nonneg hSq_nn _)) hnash
            (mul_nonneg (div_nonneg (edgeNashConst_pos hC).le zero_le_two)
              (le_min (mul_nonneg (by positivity) (le_max_left _ _)) (by positivity)))
            (mul_nonneg (le_trans (by positivity) hcoeff_ge) (pow_nonneg hSq_nn _))
        refine le_trans ?_ hstep1
        have hfac_nn : 0 ≤ 2 * (s : ℝ) * S_q ^ (s - 1) :=
          mul_nonneg (by positivity) (pow_nonneg hSq_pos.le _)
        have hnc_nn : 0 ≤ edgeNashConst C_gap / 2 :=
          div_nonneg (edgeNashConst_pos hC).le zero_le_two
        rw [mul_min_of_nonneg _ _ hnc_nn, mul_min_of_nonneg _ _ hfac_nn]
        refine min_le_min ?_ ?_
        · calc κ₀ * Y ω ≤ κ₀ * S_q ^ s := mul_le_mul_of_nonneg_left hY_le_Sq hκ₀.le
            _ = 2 * (s : ℝ) * S_q ^ (s - 1) * ((edgeNashConst C_gap / 2) *
                  (ρ ^ (-(1 : ℝ) / 2) * (S_q / 2))) := by
                rw [show S_q ^ s = S_q ^ (s - 1) * S_q by
                  rw [← pow_succ, Nat.sub_add_cancel hs1]]
                dsimp only [κ₀]; ring
            _ ≤ _ := by have := edgeNashConst_pos hC; gcongr
        · have hZ_rpow : (Z ω) ^ α = S_p ^ ((2 : ℝ) / 3) := by
            rw [hZ_eq, ← Real.rpow_natCast,
              ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
            congr 1; dsimp only [α]; push_cast; field_simp
          have hY_rpow : (Y ω) ^ (1 + α) ≤ S_q ^ (s - 1) * S_q ^ ((4 : ℝ) / 3) := by
            have h1 : (Y ω) ^ (1 + α) ≤ (S_q ^ s) ^ (1 + α) :=
              Real.rpow_le_rpow (hY_nn ω) hY_le_Sq (by linarith)
            refine h1.trans_eq ?_
            rw [← Real.rpow_natCast S_q s, ← Real.rpow_mul hSq_pos.le,
              ← Real.rpow_natCast S_q (s - 1), ← Real.rpow_add hSq_pos]
            congr 1; dsimp only [α]; rw [Nat.cast_sub hs1, Nat.cast_one]; field_simp; ring
          have h2_43 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) := by
            rw [one_div (4 : ℝ), one_div (2 : ℝ), Real.inv_rpow zero_le_two, inv_le_inv₀
              (by norm_num) (Real.rpow_pos_of_pos zero_lt_two _)]
            calc (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 4 := by norm_num
          have hX_43 : (1 / 4 : ℝ) * S_q ^ ((4 : ℝ) / 3) ≤ X ^ ((4 : ℝ) / 3) := by
            calc (1 / 4 : ℝ) * S_q ^ ((4 : ℝ) / 3)
                ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) * S_q ^ ((4 : ℝ) / 3) :=
                  mul_le_mul_of_nonneg_right h2_43 (by positivity)
              _ = (S_q / 2) ^ ((4 : ℝ) / 3) := by
                  rw [← Real.mul_rpow (by norm_num) hSq_pos.le]; congr 1; ring
              _ ≤ X ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hX_ge (by norm_num)
          rw [hZ_rpow]
          have hS_p_nn : 0 ≤ S_p ^ ((2 : ℝ) / 3) :=
            Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _
          calc γ₀ * (Y ω) ^ (1 + α) / S_p ^ ((2 : ℝ) / 3)
              ≤ γ₀ * (S_q ^ (s - 1) * S_q ^ ((4 : ℝ) / 3)) / S_p ^ ((2 : ℝ) / 3) := by gcongr
            _ = 2 * (s : ℝ) * S_q ^ (s - 1) * ((edgeNashConst C_gap / 2) *
                  ((N : ℝ) ^ ((1 : ℝ) / 3) * ((1 / 4 : ℝ) * S_q ^ ((4 : ℝ) / 3)) /
                    S_p ^ ((2 : ℝ) / 3))) := by dsimp only [γ₀]; ring
            _ ≤ _ := by have := edgeNashConst_pos hC; gcongr
    · have hnot : ω ∉ G_rig ∩ E_state := fun h ↦ hωG h.1
      have hY0 : Y ω = 0 := Set.indicator_of_notMem hnot _
      have hg0 : g ω = 0 := by
        dsimp only [g]; rw [hY0, mul_zero, Real.zero_rpow (by linarith), mul_zero, zero_div,
          min_self]
      rw [hg0]
      exact mul_nonneg (mul_nonneg (le_trans (by positivity) hcoeff_ge)
        (pow_nonneg hSq_nn _)) hdir_nn
  have hg_int_eq : ∫ ω, g ω ∂μ = ∫ ω in E_state, g ω ∂μ := by
    rw [← integral_indicator hE_m]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ E_state
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      have hnot : ω ∉ G_rig ∩ E_state := fun h ↦ hω h.2
      have hY0 : Y ω = 0 := Set.indicator_of_notMem hnot _
      dsimp only [g]; rw [hY0, mul_zero, Real.zero_rpow (by linarith), mul_zero, zero_div, min_self]
  have hD_ge : min (κ * ∫ ω, Y ω ∂μ) (γ * (∫ ω, Y ω ∂μ) ^ (1 + α)) ≤
      ∫ ω in E_state,
        (let lam := realSortedEigenvalues (coupledOUH T M k ω)
         let mu := realSortedEigenvalues (coupledOUW T M k ω)
         let w := fun i ↦ lam i - mu i
         (2 * (s : ℝ) * (2 * (q : ℝ) - 1) / (q : ℝ)) *
           (∑ i : Fin N, w i ^ (2 * q)) ^ (s - 1) *
           dysonDirichletForm N lam mu (fun i ↦ w i ^ q)) ∂μ := by
    have hκ_eq : κ₀ / 2 = κ := by dsimp only [κ₀, κ]; rw [dysonKappaConst_def]; ring
    have hγ_le : γ ≤ (γ₀ / (2 : ℝ) ^ (1 + α)) / Z_bd ^ α := by
      have h2le : (2 : ℝ) ^ (1 + α) ≤ 4 := by
        have hα1 : α ≤ 1 := by
          dsimp only [α]
          have hs_pos : (0 : ℝ) < 3 * (s : ℝ) := by positivity
          have hs1' : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
          exact (div_le_one hs_pos).mpr (by linarith)
        calc (2 : ℝ) ^ (1 + α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 4 := by norm_num
      have h1 : γ₀ / 4 ≤ γ₀ / (2 : ℝ) ^ (1 + α) :=
        div_le_div_of_nonneg_left hγ₀.le (Real.rpow_pos_of_pos zero_lt_two _) h2le
      have h2 : γ₀ / 4 = (s : ℝ) * dysonGammaConst C_gap * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        dsimp only [γ₀]; rw [dysonGammaConst_def]; ring
      dsimp only [γ]; rw [← h2]; exact div_le_div_of_nonneg_right h1 (by positivity)
    have hmin_le : min (κ * ∫ ω, Y ω ∂μ) (γ * (∫ ω, Y ω ∂μ) ^ (1 + α)) ≤
        min ((κ₀ / 2) * ∫ ω, Y ω ∂μ)
          ((γ₀ / (2 : ℝ) ^ (1 + α)) * (∫ ω, Y ω ∂μ) ^ (1 + α) / Z_bd ^ α) := by
      rw [hκ_eq, show (γ₀ / (2 : ℝ) ^ (1 + α)) * (∫ ω, Y ω ∂μ) ^ (1 + α) / Z_bd ^ α =
        ((γ₀ / (2 : ℝ) ^ (1 + α)) / Z_bd ^ α) * (∫ ω, Y ω ∂μ) ^ (1 + α) by ring]
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_right hγ_le
        (Real.rpow_nonneg (integral_nonneg hY_nn) _))
    exact hmin_le.trans (hE_nash.trans (by
      rw [hg_int_eq]; exact setIntegral_mono_on hg_int.integrableOn hD_int hE_m hpt_D))
  have hGrig_prob : μ.real G_rigᶜ ≤ 2 * p_bad := by
    have ht_mem : (k : ℝ) * (T / (M : ℝ)) ∈ Set.Icc 0 T := by
      refine ⟨by positivity, ?_⟩
      have hle : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.le
      calc (k : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = T := mul_div_cancel₀ T (Nat.cast_pos.mpr hM).ne'
    have hEc_m : MeasurableSet (dysonRigidityEvent N C_gap ρ)ᶜ :=
      (measurableSet_dysonRigidityEvent N C_gap ρ).compl
    have hH_bad : μ.real (coupledOUH T M k ⁻¹' (dysonRigidityEvent N C_gap ρ)ᶜ) ≤ p_bad := by
      rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUH T M k) hEc_m,
        law_coupledOUH (fun i j ↦ (hS₀ i j).1) hT0.le hM k hk.le,
        Measure.map_apply (continuous_symmRealMatrixOfCoords N).measurable hEc_m, ← measureReal_def]
      exact hRigH _ ht_mem
    have hW_bad : μ.real (coupledOUW T M k ⁻¹' (dysonRigidityEvent N C_gap ρ)ᶜ) ≤ p_bad := by
      rw [measureReal_def, ← Measure.map_apply (measurable_coupledOUW T M k) hEc_m,
        law_coupledOUW S₀ hT0.le hM k hk.le,
        Measure.map_apply (measurable_goeScaledMatrix N) hEc_m, ← measureReal_def]
      exact hRigW
    have hsub : G_rigᶜ ⊆ (coupledOUH T M k ⁻¹' (dysonRigidityEvent N C_gap ρ)ᶜ) ∪
        (coupledOUW T M k ⁻¹' (dysonRigidityEvent N C_gap ρ)ᶜ) := by
      intro ω hω; simp only [G_rig, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage,
        not_and_or] at hω; exact hω
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
  have hGrig_int : ∫ ω in G_rigᶜ, Φk ω ∂μ ≤ (2 * (N : ℝ)) ^ 128 * Real.sqrt (M_256 * p_bad) := by
    have hcs := setIntegral_le_sqrt_mul_sqrt_real (μ := μ) hGm.compl hΦk_int hΦk2_int
    have hsq := dysonMomentPow_coupledOU_sq_integral_le hqs hb hS₀ hT0.le hM hk.le hMomH hMomW
    have hprod : Real.sqrt (2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256) *
        Real.sqrt (2 * p_bad) = 2 * (N : ℝ) ^ s * (2 : ℝ) ^ 128 * Real.sqrt (M_256 * p_bad) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * (N : ℝ) ^ (2 * s) * (2 : ℝ) ^ 256 * M_256 * (2 * p_bad) =
          (2 * (N : ℝ) ^ s * (2 : ℝ) ^ 128) ^ 2 * (M_256 * p_bad) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hNpow : 2 * (N : ℝ) ^ s ≤ (N : ℝ) ^ 128 := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      calc 2 * (N : ℝ) ^ s ≤ (N : ℝ) * (N : ℝ) ^ s := by gcongr
        _ = (N : ℝ) ^ (s + 1) := by rw [pow_succ']
        _ ≤ (N : ℝ) ^ 128 := pow_le_pow_right₀ (by linarith) (by omega)
    exact hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hsq) (Real.sqrt_le_sqrt hGrig_prob)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (by
      rw [hprod, mul_pow]
      have h1 : 2 * (N : ℝ) ^ s * (2 : ℝ) ^ 128 ≤ (2 : ℝ) ^ 128 * (N : ℝ) ^ 128 := by
        have := mul_le_mul_of_nonneg_right hNpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 128); linarith
      exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)))
  have hIY_ge : max 0 (u - ∫ ω in E_stateᶜ, Φk ω ∂μ) ≤ ∫ ω, Y ω ∂μ := by
    refine max_le (integral_nonneg hY_nn) ?_
    have h1 : (∫ ω, Φk ω ∂μ) - (2 / (N : ℝ)) ^ s * Z_bd ≤
        (∫ ω, Y ω ∂μ) + (∫ ω in G_rigᶜ, Φk ω ∂μ) + ∫ ω in E_stateᶜ, Φk ω ∂μ := by
      have h2 : (∫ ω, Φk ω ∂μ) - (2 / (N : ℝ)) ^ s * ∫ ω, Z ω ∂μ =
          ∫ ω, (Φk ω - (2 / (N : ℝ)) ^ s * Z ω) ∂μ := by
        rw [integral_sub hΦk_int (hZ_int.const_mul _), integral_const_mul]
      have h3 : ∫ ω, (Φk ω - (2 / (N : ℝ)) ^ s * Z ω) ∂μ ≤
          (∫ ω, Y ω ∂μ) + ∫ ω in (G_rig ∩ E_state)ᶜ, Φk ω ∂μ := by
        have hsub_int : Integrable (fun ω ↦ Φk ω - (2 / (N : ℝ)) ^ s * Z ω) μ :=
          hΦk_int.sub (hZ_int.const_mul _)
        rw [← integral_add_compl (hGm.inter hE_m) hsub_int]
        refine add_le_add ?_ ?_
        · rw [← integral_indicator (hGm.inter hE_m)]
          exact integral_mono (hsub_int.indicator (hGm.inter hE_m)) hY_int fun ω ↦ by
            dsimp only [Y]; by_cases hω : ω ∈ G_rig ∩ E_state
            · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact le_max_right _ _
            · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
        · exact setIntegral_mono_on hsub_int.integrableOn hΦk_int.integrableOn
            (hGm.inter hE_m).compl fun ω _ ↦
              sub_le_self _ (mul_nonneg (by positivity) (dysonMomentPow_nonneg _ _ _))
      have h4 : ∫ ω in (G_rig ∩ E_state)ᶜ, Φk ω ∂μ ≤
          (∫ ω in G_rigᶜ, Φk ω ∂μ) + ∫ ω in E_stateᶜ, Φk ω ∂μ := by
        rw [Set.compl_inter, ← integral_indicator (hGm.compl.union hE_m.compl),
          ← integral_indicator hGm.compl, ← integral_indicator hE_m.compl,
          ← integral_add (hΦk_int.indicator hGm.compl) (hΦk_int.indicator hE_m.compl)]
        refine integral_mono (hΦk_int.indicator (hGm.compl.union hE_m.compl))
          ((hΦk_int.indicator hGm.compl).add (hΦk_int.indicator hE_m.compl)) fun ω ↦ ?_
        have hΦnn : 0 ≤ Φk ω := dysonMomentPow_nonneg _ _ _
        by_cases h1 : ω ∈ G_rigᶜ <;> by_cases h2 : ω ∈ E_stateᶜ
        · rw [Set.indicator_of_mem (Or.inl h1), Set.indicator_of_mem h1,
            Set.indicator_of_mem h2]; linarith
        · rw [Set.indicator_of_mem (Or.inl h1), Set.indicator_of_mem h1,
            Set.indicator_of_notMem h2, add_zero]
        · rw [Set.indicator_of_mem (Or.inr h2), Set.indicator_of_notMem h1,
            Set.indicator_of_mem h2, zero_add]
        · have hnot : ω ∉ G_rigᶜ ∪ E_stateᶜ := fun h ↦ h.elim h1 h2
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h1,
            Set.indicator_of_notMem h2, add_zero]
      have h5 : (2 / (N : ℝ)) ^ s * ∫ ω, Z ω ∂μ ≤ (2 / (N : ℝ)) ^ s * Z_bd :=
        mul_le_mul_of_nonneg_left hZ_le (by positivity)
      linarith
    have hIY_nn : 0 ≤ ∫ ω, Y ω ∂μ := integral_nonneg hY_nn
    have h6 : u - ∫ ω in E_stateᶜ, Φk ω ∂μ ≤ ∫ ω, Y ω ∂μ := by
      dsimp only [u]; rcases le_total 0 ((∫ ω, Φk ω ∂μ) - B) with hge | hle
      · rw [max_eq_right hge]; dsimp only [B]; linarith
      · rw [max_eq_left hle]
        have he_nn : 0 ≤ ∫ ω in E_stateᶜ, Φk ω ∂μ :=
          setIntegral_nonneg hE_m.compl fun ω _ ↦ dysonMomentPow_nonneg _ _ _
        linarith
    exact h6
  have he_nn : 0 ≤ ∫ ω in E_stateᶜ, Φk ω ∂μ :=
    setIntegral_nonneg hE_m.compl fun ω _ ↦ dysonMomentPow_nonneg q s _
  have hlip := min_nash_lipschitz_sub hκ_pos hγ_pos hα_pos (show 0 ≤ u from le_max_left _ _) he_nn
  have hmono : min (κ * max 0 (u - ∫ ω in E_stateᶜ, Φk ω ∂μ))
      (γ * (max 0 (u - ∫ ω in E_stateᶜ, Φk ω ∂μ)) ^ (1 + α)) ≤
      min (κ * ∫ ω, Y ω ∂μ) (γ * (∫ ω, Y ω ∂μ) ^ (1 + α)) :=
    min_le_min (mul_le_mul_of_nonneg_left hIY_ge hκ_pos.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _) hIY_ge (by linarith))
        hγ_pos.le)
  linarith

end ProbabilityTheory
