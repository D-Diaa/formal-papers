module

public import PaperLib.Probability.JumpDirichletHeatKernel.MeyerComparison
public import PaperLib.Probability.JumpDirichletHeatKernel.BallSurvival
public import PaperLib.Probability.JumpDirichletHeatKernel.NashUltracontractivity

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Whole-Space Diagonal Heat-Kernel Bound and Truncated Nonlocal Generator

This module proves:
1. Bilinear-to-pointwise reduction for the continuous ambient heat kernel `p t x y` via shrinking
   ball indicators;
2. The global on-diagonal whole-space upper bound `p t x y ≤ C * exp t * t ^ (-d / α)` via the
   global shifted Nash inequality (`exists_nashConst_fullJumpForm`) and `power_ode_decay_le`;
3. The truncated nonlocal generator `truncatedNonlocalGenerator` and its Green identity
   `⟪truncatedGenerator hsys hρ v, u⟫_ℝ = ∫ x, v x * truncatedNonlocalGenerator β α ψ κ ρ u x`,
   together with an elementary iterative integral Gronwall lemma.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Nat

namespace ProbabilityTheory

/-! ### 1. Bilinear-to-Pointwise Heat-Kernel Reduction -/

section BilinearToPointwise

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma ae_of_ae_restrict_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (h : f =ᵐ[μ.restrict Set.univ] g) : f =ᵐ[μ] g := by
  rwa [Measure.restrict_univ] at h

/-- Indicator function of `Metric.ball x₀ r` as an element of `L²(ℝ^d)`. -/
noncomputable def ballIndicatorLp (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (show MemLp ((Metric.ball x₀ r).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2
      (volume.restrict Set.univ) by
    rw [Measure.restrict_univ]
    exact memLp_indicator_const 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)).toLp
    ((Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ)))

lemma coeFn_ballIndicatorLp (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (ballIndicatorLp x₀ r : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (Metric.ball x₀ r).indicator (fun _ ↦ (1 : ℝ)) := by
  have hmem : MemLp ((Metric.ball x₀ r).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2
      (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact memLp_indicator_const 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  exact ae_of_ae_restrict_univ hmem.coeFn_toLp

lemma ballIndicatorLp_nonneg (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (ballIndicatorLp x₀ r : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [coeFn_ballIndicatorLp x₀ r] with x hx
  rw [hx]
  by_cases h : x ∈ Metric.ball x₀ r
  · simp [h]
  · simp [h]

lemma integrable_ballIndicatorLp (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Integrable (ballIndicatorLp x₀ r : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
  have hi : Integrable ((Metric.ball x₀ r).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
      volume :=
    (integrableOn_const (s := Metric.ball x₀ r) (C := (1 : ℝ))
      (hs := measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
  exact hi.congr (coeFn_ballIndicatorLp x₀ r).symm

lemma integral_ballIndicatorLp (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∫ x, (ballIndicatorLp x₀ r : EuclideanSpace ℝ (Fin d) → ℝ) x =
      volume.real (Metric.ball x₀ r) := by
  rw [integral_congr_ae (coeFn_ballIndicatorLp x₀ r),
    integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

/-- Bilinear pairing of the whole-space semigroup with two ball indicators equals the double
integral of `p t x y` over the two balls. -/
theorem inner_wholeSpaceSemigroup_ballIndicator_eq (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {t : ℝ} (ht : 0 < t) (x₀ y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ⟪(killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t
        (ballIndicatorLp x₀ r), ballIndicatorLp y₀ r⟫_ℝ =
      ∫ y in Metric.ball y₀ r, ∫ x in Metric.ball x₀ r, p t x y := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ
  have hp_eq : pD Set.univ = p := hsys.killedFamily.pD_univ
  have ht_nn : 0 < (t.toNNReal : ℝ) := by rw [Real.coe_toNNReal t ht.le]; exact ht
  have hcoe := coeFn_kernelCLM hp ht_nn (ballIndicatorLp x₀ r)
  rw [← killedSemigroup_realOperator hsys isOpen_univ t] at hcoe
  have hSf_ae : ((killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t
      (ballIndicatorLp x₀ r) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun y ↦ ∫ x in Metric.ball x₀ r, p t x y := by
    refine (ae_of_ae_restrict_univ hcoe).trans (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [setIntegral_univ, Real.coe_toNNReal t ht.le, hp_eq,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ballIndicatorLp x₀ r] with x hx
    rw [hx, ← hp_eq, hp.symm ht y x, hp_eq]
    by_cases hxB : x ∈ Metric.ball x₀ r <;> simp [hxB]
  rw [L2.inner_def, setIntegral_univ, ← integral_indicator Metric.isOpen_ball.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [hSf_ae, coeFn_ballIndicatorLp y₀ r] with y h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2]
  by_cases hyB : y ∈ Metric.ball y₀ r <;> simp [hyB]

/-- Shrinking-ball reduction: if the bilinear form of `P_t` on indicators of balls around `x₀` and
`y₀` is bounded by `M * |B(x₀, r)| * |B(y₀, r)|` for all small `r > 0`, then `p t x₀ y₀ ≤ M`. -/
theorem pointwise_le_of_bilinear_ball_bound (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {t : ℝ} (ht : 0 < t) {x₀ y₀ : EuclideanSpace ℝ (Fin d)} {M r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbound : ∀ r ∈ Ioo 0 r₀,
      ⟪(killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t
          (ballIndicatorLp x₀ r), ballIndicatorLp y₀ r⟫_ℝ ≤
        M * volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r)) :
    p t x₀ y₀ ≤ M := by
  have hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2) (Set.univ ×ˢ Set.univ) := by
    rw [← hsys.killedFamily.pD_univ]
    exact hsys.killedFamily.continuousOn_space isOpen_univ ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hca : ContinuousAt (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p t q.1 q.2) (x₀, y₀) := by
    rw [Set.univ_prod_univ] at hcont
    exact hcont.continuousAt Filter.univ_mem
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hca ε hε
  set r : ℝ := min (r₀ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hδ_pos)
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_ltδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hpt : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball y₀ r, p t x₀ y₀ - ε ≤ p t x y := by
    intro x hx y hy
    have hdist : dist (x, y) (x₀, y₀) < δ := by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hx).trans hr_ltδ) ((Metric.mem_ball.mp hy).trans hr_ltδ)
    have hdiff := hδ hdist
    rw [Real.dist_eq] at hdiff
    linarith [(abs_lt.mp hdiff).1]
  have hvol_x : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr_pos).ne' measure_ball_lt_top.ne
  have hvol_y : 0 < volume.real (Metric.ball y₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₀ hr_pos).ne' measure_ball_lt_top.ne
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ
  have hp_eq : pD Set.univ = p := hsys.killedFamily.pD_univ
  have hlow : (p t x₀ y₀ - ε) * volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) ≤
      ∫ y in Metric.ball y₀ r, ∫ x in Metric.ball x₀ r, p t x y := by
    have hinner : ∀ y ∈ Metric.ball y₀ r,
        (p t x₀ y₀ - ε) * volume.real (Metric.ball x₀ r) ≤ ∫ x in Metric.ball x₀ r, p t x y := by
      intro y hy
      have hint_x : IntegrableOn (fun x ↦ p t x y) (Metric.ball x₀ r) volume := by
        have h1 := hp.integrable ht y
        have h2 : Integrable (fun x ↦ p t x y) volume :=
          h1.congr (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht y x, hp_eq])
        exact h2.integrableOn
      calc (p t x₀ y₀ - ε) * volume.real (Metric.ball x₀ r)
          = ∫ _x in Metric.ball x₀ r, (p t x₀ y₀ - ε) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Metric.ball x₀ r, p t x y :=
            setIntegral_mono_on
              (integrableOn_const (s := Metric.ball x₀ r) (hs := measure_ball_lt_top.ne)) hint_x
              Metric.isOpen_ball.measurableSet fun x hx ↦ hpt x hx y hy
    have hint_y : IntegrableOn (fun y ↦ ∫ x in Metric.ball x₀ r, p t x y)
        (Metric.ball y₀ r) volume := by
      have hmeas_p : StronglyMeasurable
          (Function.uncurry fun y x : EuclideanSpace ℝ (Fin d) ↦ p t x y) := by
        have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD Set.univ t q.2 q.1) :=
          hp.measurable.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
        have h2 : (Function.uncurry fun y x : EuclideanSpace ℝ (Fin d) ↦ p t x y) =
            fun q ↦ pD Set.univ t q.2 q.1 := by
          ext q; rw [Function.uncurry_apply_pair, hp_eq]
        rw [h2]
        exact h1.stronglyMeasurable
      have hmeas_int : AEStronglyMeasurable
          (fun y ↦ ∫ x in Metric.ball x₀ r, p t x y) (volume.restrict (Metric.ball y₀ r)) :=
        hmeas_p.integral_prod_right.aestronglyMeasurable
      refine (integrableOn_const (s := Metric.ball y₀ r) (C := (1 : ℝ))
        (hs := measure_ball_lt_top.ne)).mono' hmeas_int (ae_of_all _ fun y ↦ ?_)
      have hnn : 0 ≤ ∫ x in Metric.ball x₀ r, p t x y :=
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦ by
          rw [← hp_eq]; exact hp.nonneg ht x y
      rw [Real.norm_of_nonneg hnn]
      have hint_full : Integrable (fun x ↦ p t x y) volume :=
        (hp.integrable ht y).congr (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht y x, hp_eq])
      calc ∫ x in Metric.ball x₀ r, p t x y
          ≤ ∫ x, p t x y :=
            setIntegral_le_integral hint_full (ae_of_all _ fun x ↦ by
              rw [← hp_eq]; exact hp.nonneg ht x y)
        _ = survivalProb (pD Set.univ) Set.univ t y volume := by
            rw [survivalProb_apply, setIntegral_univ]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by
              dsimp only; rw [← hp_eq, hp.symm ht x y])
        _ ≤ 1 := hp.survivalProb_le_one ht y
    calc (p t x₀ y₀ - ε) * volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r)
        = ∫ _y in Metric.ball y₀ r, (p t x₀ y₀ - ε) * volume.real (Metric.ball x₀ r) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Metric.ball y₀ r, ∫ x in Metric.ball x₀ r, p t x y :=
          setIntegral_mono_on
            (integrableOn_const (s := Metric.ball y₀ r) (hs := measure_ball_lt_top.ne)) hint_y
            Metric.isOpen_ball.measurableSet hinner
  have hup := hbound r ⟨hr_pos, hr_lt⟩
  rw [inner_wholeSpaceSemigroup_ballIndicator_eq hsys ht x₀ y₀ r] at hup
  have hprod_pos : 0 < volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) :=
    mul_pos hvol_x hvol_y
  have hle : (p t x₀ y₀ - ε) * (volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r)) ≤
      M * (volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r)) := by
    linarith
  have := le_of_mul_le_mul_right hle hprod_pos
  linarith

end BilinearToPointwise

/-! ### 2. Global Whole-Space On-Diagonal Upper Bound via Shifted Nash -/

section DiagonalUpper

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Polymorphic Hilbert-space derivative of `s ↦ exp (-a * s) * ‖Ts s f‖²` for `f ∈ D(A)`. -/
lemma hasDerivAt_exp_mul_semigroup_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H) (a : ℝ)
    (f : Ts.domain) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ Real.exp (-a * r) * ⟪Ts.realOperator r f.1, Ts.realOperator r f.1⟫_ℝ)
      (Real.exp (-a * s) *
        (2 * ⟪Ts.generator ⟨Ts.realOperator s f.1, by
            rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain f.2⟩,
          Ts.realOperator s f.1⟫_ℝ -
        a * ⟪Ts.realOperator s f.1, Ts.realOperator s f.1⟫_ℝ)) s := by
  have hd_u : HasDerivAt (fun r ↦ Ts.realOperator r f.1)
      (Ts.generator ⟨Ts.realOperator s f.1, by
        rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain f.2⟩) s :=
    (Ts.realOperator_hasDerivWithinAt_Ici f hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hd_sq := hd_u.inner ℝ hd_u
  have hd_exp : HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -a * r) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    simpa [mul_comm] using h1.exp
  refine (hd_exp.mul hd_sq).congr_deriv ?_
  have hcomm : ⟪Ts.realOperator s f.1, Ts.generator ⟨Ts.realOperator s f.1, by
        rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain f.2⟩⟫_ℝ =
      ⟪Ts.generator ⟨Ts.realOperator s f.1, by
        rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain f.2⟩,
      Ts.realOperator s f.1⟫_ℝ := real_inner_comm _ _
  rw [hcomm]
  ring

private lemma semigroup_l1_to_l2_ode_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ts : TauCeti.Semigroups.StronglyContinuousSemigroup H)
    {a θ κ_ode t : ℝ} (hθ : 0 < θ) (hκ : 0 < κ_ode) (ht : 0 < t)
    (h : Ts.domain)
    (hdiff : ∀ s ∈ Ioo 0 t,
      Real.exp (-a * s) *
          (2 * ⟪Ts.generator ⟨Ts.realOperator s h.1, by
              rw [Ts.generator_domain]; exact Ts.realOperator_mem_domain h.2⟩,
            Ts.realOperator s h.1⟫_ℝ -
          a * ⟪Ts.realOperator s h.1, Ts.realOperator s h.1⟫_ℝ) ≤
        -κ_ode * (Real.exp (-a * s) * ⟪Ts.realOperator s h.1, Ts.realOperator s h.1⟫_ℝ) ^ (1 + θ)) :
    ⟪Ts.realOperator t h.1, Ts.realOperator t h.1⟫_ℝ ≤
      Real.exp (a * t) * (θ * κ_ode * t) ^ (-1 / θ) := by
  let ψh : ℝ → ℝ := fun s ↦ Real.exp (-a * s) * ⟪Ts.realOperator s h.1, Ts.realOperator s h.1⟫_ℝ
  have hcont : ContinuousOn ψh (Icc 0 t) := by
    have hS_cont : ContinuousOn (fun s ↦ Ts.realOperator s h.1) (Icc 0 t) :=
      (Ts.realOperator_continuousOn_Ici h.1).mono Icc_subset_Ici_self
    have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-a * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact hexp_cont.continuousOn.mul (hS_cont.inner hS_cont)
  have hnn : ∀ s ∈ Icc 0 t, 0 ≤ ψh s := fun s _ ↦
    mul_nonneg (Real.exp_nonneg _) real_inner_self_nonneg
  have hdecay := power_ode_decay_le hθ hκ hcont hnn
    (fun s hs _ ↦ ⟨_, hasDerivAt_exp_mul_semigroup_sq Ts a h hs.1, hdiff s hs⟩) ht le_rfl
  have hψt : ⟪Ts.realOperator t h.1, Ts.realOperator t h.1⟫_ℝ = Real.exp (a * t) * ψh t := by
    dsimp only [ψh]
    rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hψt]
  exact mul_le_mul_of_nonneg_left hdecay (Real.exp_nonneg _)

/-- Global $L^1 \to L^2$ ultracontractive bound for the whole-space semigroup:
`‖P_t f‖₂² ≤ C * exp (2 * t) * t ^ (-d / α) * (∫ f)²` for all `t > 0` and nonnegative
`f ∈ L¹ ∩ L²`. -/
theorem exists_wholeSpaceSemigroup_l1_to_l2_diag (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∀ {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))},
        (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin d) → ℝ) →
        Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume →
        ⟪(killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t f,
          (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.realOperator t f⟫_ℝ ≤
          C * Real.exp (2 * t) * t ^ (-(d : ℝ) / α) *
            (∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨C_N, hCN_pos, hNash⟩ := exists_nashConst_fullJumpForm hsys.admissible
  set θ : ℝ := α / (d : ℝ)
  have hθ_pos : 0 < θ := div_pos hα_pos hd_pos
  set C₀ : ℝ := (2 * θ / C_N) ^ (-1 / θ)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C₀, hC₀_pos, ?_⟩
  let S := (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup
  have hsymm := killedSemigroup_inner_comm hsys isOpen_univ
  -- Step 1: Prove on `S.domain`.
  have hdom : ∀ {t : ℝ}, 0 < t → ∀ (h : S.domain),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h.1 : _) →
      Integrable (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ⟪S.realOperator t h.1, S.realOperator t h.1⟫_ℝ ≤
        C₀ * Real.exp (2 * t) * t ^ (-(d : ℝ) / α) *
          (∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    intro t ht h hh_nn hh_int
    set I₁ : ℝ := ∫ x, (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) x
    have hI₁_nn : 0 ≤ I₁ := integral_nonneg_of_ae hh_nn
    rcases eq_or_lt_of_le hI₁_nn with hI₁_zero | hI₁_pos
    · have hh_zero : (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hh_nn hh_int).mp hI₁_zero.symm
      have hh_eq0 : h.1 = 0 := by
        refine Lp.ext ?_
        have hzero_rest : (h.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Set.univ] 0 := by
          simpa only [Measure.restrict_univ] using hh_zero
        exact hzero_rest.trans (Lp.coeFn_zero ℝ 2 (volume.restrict Set.univ)).symm
      rw [hh_eq0, map_zero, inner_zero_left]
      positivity
    · set κ_ode : ℝ := 2 * C_N⁻¹ * I₁ ^ (-(2 * α / (d : ℝ)))
      have hκ_pos : 0 < κ_ode := by positivity
      have hdiff : ∀ s ∈ Ioo 0 t,
          Real.exp (-2 * s) *
              (2 * ⟪S.generator ⟨S.realOperator s h.1, by
                  rw [S.generator_domain]; exact S.realOperator_mem_domain h.2⟩,
                S.realOperator s h.1⟫_ℝ -
              2 * ⟪S.realOperator s h.1, S.realOperator s h.1⟫_ℝ) ≤
            -κ_ode * (Real.exp (-2 * s) *
              ⟪S.realOperator s h.1, S.realOperator s h.1⟫_ℝ) ^ (1 + θ) := by
        intro s hs
        set u := S.realOperator s h.1
        have hu_mem : u ∈ S.generator.domain := by
          rw [S.generator_domain]; exact S.realOperator_mem_domain h.2
        have hu_dom : u ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) :=
          (mem_semigroupFormDom_of_mem_generator hsymm ⟨u, hu_mem⟩).1
        obtain ⟨hu_nn, hu_int, hu_l1⟩ := wholeSpaceSemigroup_nonneg_l1 hsys hs.1.le hh_nn hh_int
        have hu_mem2 : MemLp (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
          simpa only [Measure.restrict_univ] using Lp.memLp u
        let u₀ := hu_mem2.aestronglyMeasurable.mk (u : EuclideanSpace ℝ (Fin d) → ℝ)
        have hu₀_meas : Measurable u₀ :=
          hu_mem2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        have hu₀_ae : u₀ =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ) :=
          hu_mem2.aestronglyMeasurable.ae_eq_mk.symm
        have hu₀_dom := (semigroupFormDom_ambient_iff hsys hu₀_meas hu₀_ae).mp hu_dom
        have hgen_eq : ⟪S.generator ⟨u, hu_mem⟩, u⟫_ℝ =
            -(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀ := by
          have h1 := semigroupFormBilin_eq_neg_inner_generator hsymm ⟨u, hu_mem⟩ hu_dom
          have h2 :=
            semigroupFormBilin_ambient_eq hsys hu_dom hu_dom hu₀_meas hu₀_meas hu₀_ae hu₀_ae
          linarith
        have hsq_eq : ⟪u, u⟫_ℝ = ∫ x, u₀ x ^ 2 := by
          rw [L2.inner_def, setIntegral_univ]
          refine integral_congr_ae ?_
          filter_upwards [hu₀_ae] with x hx
          rw [RCLike.inner_apply, conj_trivial, hx, sq]
        have hu₀_mem2 : MemLp u₀ 2 volume := hu_mem2.ae_eq hu₀_ae.symm
        have hu₀_int : Integrable u₀ volume := hu_int.congr hu₀_ae.symm
        have hu₀_abs_le : ∫ x, |u₀ x| ≤ I₁ := by
          have h1 : ∫ x, |u₀ x| = ∫ x, (u : EuclideanSpace ℝ (Fin d) → ℝ) x := by
            refine integral_congr_ae ?_
            filter_upwards [hu₀_ae, hu_nn] with x h1 h2
            rw [h1, abs_of_nonneg h2]
          rw [h1]; exact hu_l1
        have hNash_u := hNash u₀ hu₀_dom hu₀_mem2 hu₀_int
        have hI1_pow : (∫ x, |u₀ x|) ^ (2 * α / (d : ℝ)) ≤ I₁ ^ (2 * α / (d : ℝ)) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hu₀_abs_le (by positivity)
        have hEs_nn : 0 ≤ (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀ +
            ∫ x, u₀ x ^ 2 := by
          have hE_nn : 0 ≤ nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀ :=
            nonlocalEuclideanDirichletForm_self_nonneg hsys.admissible.hasTemperingProfile
              hsys.admissible.hasEllipticHolderJumpCoeff Set.univ u₀
          exact add_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hNash_I1 : ⟪u, u⟫_ℝ ^ (1 + θ) ≤
            C_N * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀ +
              ⟪u, u⟫_ℝ) * I₁ ^ (2 * α / (d : ℝ)) := by
          rw [hsq_eq]
          exact hNash_u.trans (mul_le_mul_of_nonneg_left hI1_pow (mul_nonneg hCN_pos.le hEs_nn))
        have hEs_ge : C_N⁻¹ * I₁ ^ (-(2 * α / (d : ℝ))) * ⟪u, u⟫_ℝ ^ (1 + θ) ≤
            (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀ + ⟪u, u⟫_ℝ := by
          have hprod_pos : 0 < C_N * I₁ ^ (2 * α / (d : ℝ)) := by positivity
          have h1 : ⟪u, u⟫_ℝ ^ (1 + θ) ≤
              (C_N * I₁ ^ (2 * α / (d : ℝ))) *
                ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀ +
                  ⟪u, u⟫_ℝ) := by
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hprod_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul] at h2
          refine le_trans ?_ h2
          rw [mul_inv, ← Real.rpow_neg hI₁_pos.le]
        have hexp_ge : (Real.exp (-2 * s) * ⟪u, u⟫_ℝ) ^ (1 + θ) ≤
            Real.exp (-2 * s) * ⟪u, u⟫_ℝ ^ (1 + θ) := by
          rw [Real.mul_rpow (Real.exp_nonneg _) real_inner_self_nonneg, ← Real.exp_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg real_inner_self_nonneg _)
          exact Real.exp_le_exp.mpr (by nlinarith [hs.1, hθ_pos])
        rw [hgen_eq]
        have hstep1 : Real.exp (-2 * s) *
            (2 * (-(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀) -
              2 * ⟪u, u⟫_ℝ) =
            -2 * Real.exp (-2 * s) *
              ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ u₀ + ⟪u, u⟫_ℝ) := by
          ring
        rw [hstep1]
        have hstep2 :=
          mul_le_mul_of_nonneg_left hEs_ge (mul_nonneg zero_le_two (Real.exp_nonneg (-2 * s)))
        have hstep3 := mul_le_mul_of_nonneg_left hexp_ge hκ_pos.le
        have halg : κ_ode * (Real.exp (-2 * s) * ⟪u, u⟫_ℝ ^ (1 + θ)) =
            2 * Real.exp (-2 * s) * (C_N⁻¹ * I₁ ^ (-(2 * α / (d : ℝ))) * ⟪u, u⟫_ℝ ^ (1 + θ)) := by
          dsimp only [κ_ode]; ring
        linarith
      have hode := semigroup_l1_to_l2_ode_abstract S hθ_pos hκ_pos ht h hdiff
      have hrhs : (θ * κ_ode * t) ^ (-1 / θ) = C₀ * t ^ (-(d : ℝ) / α) * I₁ ^ 2 := by
        have hfac : θ * κ_ode * t = (2 * θ / C_N) * t * I₁ ^ (-(2 * θ)) := by
          dsimp only [κ_ode, θ]
          rw [show 2 * α / (d : ℝ) = 2 * (α / (d : ℝ)) by ring]
          ring
        rw [hfac, Real.mul_rpow (by positivity) (Real.rpow_nonneg hI₁_pos.le _),
          Real.mul_rpow (by positivity) ht.le, ← Real.rpow_mul hI₁_pos.le]
        have he1 : -1 / θ = -(d : ℝ) / α := by
          dsimp only [θ]; field_simp [hd_pos.ne', hα_pos.ne']
        have he2 : -(2 * θ) * (-1 / θ) = (2 : ℕ) := by
          push_cast; field_simp [hθ_pos.ne']
        rw [he2, Real.rpow_natCast, he1]
        dsimp only [C₀]
        rw [he1]
      calc ⟪S.realOperator t h.1, S.realOperator t h.1⟫_ℝ
          ≤ Real.exp (2 * t) * (θ * κ_ode * t) ^ (-1 / θ) := hode
        _ = C₀ * Real.exp (2 * t) * t ^ (-(d : ℝ) / α) * I₁ ^ 2 := by rw [hrhs]; ring
  -- Step 2: Extend from `S.domain` to all nonnegative `f ∈ L¹ ∩ L²` via orbit averages.
  intro t ht f hf_nn hf_int
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let hSeq : ℕ → Lp ℝ 2 (volume.restrict Set.univ) := fun n ↦
    (1 / ε n) • ∫ s in Ioc 0 (ε n), S.realOperator s f
  have hh_dom : ∀ n, hSeq n ∈ S.domain := fun n ↦
    S.domain.smul_mem (1 / ε n) (S.integral_orbit_mem_domain f (ε n))
  have hh_lim : Tendsto hSeq atTop (nhds f) := by
    have hε_tend : Tendsto ε atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ by rw [mem_Ioi]; dsimp only [ε]; positivity)
    exact (S.tendsto_average_orbit_zero f).comp hε_tend
  have hbound_n : ∀ n, ⟪S.realOperator t (hSeq n), S.realOperator t (hSeq n)⟫_ℝ ≤
      C₀ * Real.exp (2 * t) * t ^ (-(d : ℝ) / α) *
        (∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := fun n ↦ by
    have hε_pos : 0 < ε n := by dsimp only [ε]; positivity
    obtain ⟨h1, h2, h3⟩ := average_orbit_nonneg_l1 hsys hε_pos hf_nn hf_int
    have hd := hdom ht ⟨hSeq n, hh_dom n⟩ h1 h2
    have hsq : (∫ x, (hSeq n : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 ≤
        (∫ x, (f : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg_of_ae h1) h3 2
    exact hd.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hlim : Tendsto (fun n ↦ ⟪S.realOperator t (hSeq n), S.realOperator t (hSeq n)⟫_ℝ) atTop
      (nhds ⟪S.realOperator t f, S.realOperator t f⟫_ℝ) :=
    ((((S.realOperator t).continuous.tendsto f).comp hh_lim).inner
      (((S.realOperator t).continuous.tendsto f).comp hh_lim))
  exact le_of_tendsto hlim (Eventually.of_forall hbound_n)

/-- **Global Whole-Space On-Diagonal Heat-Kernel Upper Bound**:
There exists `C > 0` depending only on `(d, α, ψ, κ)` such that
`p t x y ≤ C * Real.exp t * t ^ (-d / α)` for all `t > 0` and all `x, y ∈ ℝ^d`. -/
theorem exists_wholeSpace_diag_upper (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      p t x y ≤ C * Real.exp t * t ^ (-(d : ℝ) / α) := by
  obtain ⟨C₀, hC₀_pos, hl2⟩ := exists_wholeSpaceSemigroup_l1_to_l2_diag hsys
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hsys.admissible.one_le_dim
  have hα_pos : 0 < α := hsys.admissible.alpha_pos
  set C : ℝ := C₀ * (2 : ℝ) ^ ((d : ℝ) / α)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {t} ht x₀ y₀ ↦ ?_⟩
  let S := (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup
  refine pointwise_le_of_bilinear_ball_bound hsys ht zero_lt_one fun r hr ↦ ?_
  set f := ballIndicatorLp x₀ r
  set g := ballIndicatorLp y₀ r
  have hhalf : 0 < t / 2 := half_pos ht
  have hsplit : ⟪S.realOperator t f, g⟫_ℝ =
      ⟪S.realOperator (t / 2) f, S.realOperator (t / 2) g⟫_ℝ := by
    have hadd : t = t / 2 + t / 2 := by ring
    conv_lhs =>
      rw [hadd, S.realOperator_add (t / 2) (t / 2) hhalf.le hhalf.le,
        ContinuousLinearMap.comp_apply]
    exact killedSemigroup_inner_comm hsys isOpen_univ (t / 2) (S.realOperator (t / 2) f) g
  rw [hsplit]
  have hf_l2 := hl2 hhalf (ballIndicatorLp_nonneg x₀ r) (integrable_ballIndicatorLp x₀ r)
  have hg_l2 := hl2 hhalf (ballIndicatorLp_nonneg y₀ r) (integrable_ballIndicatorLp y₀ r)
  rw [integral_ballIndicatorLp] at hf_l2 hg_l2
  have hM_eq : C₀ * Real.exp (2 * (t / 2)) * (t / 2) ^ (-(d : ℝ) / α) =
      C * Real.exp t * t ^ (-(d : ℝ) / α) := by
    have hdiv : (t / 2) ^ (-(d : ℝ) / α) = t ^ (-(d : ℝ) / α) * (2 : ℝ) ^ ((d : ℝ) / α) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, show -(-(d : ℝ) / α) = (d : ℝ) / α by ring]
    rw [show 2 * (t / 2) = t by ring, hdiv]
    dsimp only [C]; ring
  rw [hM_eq] at hf_l2 hg_l2
  set M := C * Real.exp t * t ^ (-(d : ℝ) / α)
  have hM_nn : 0 ≤ M := by positivity
  have hcs : ⟪S.realOperator (t / 2) f, S.realOperator (t / 2) g⟫_ℝ ≤
      Real.sqrt ⟪S.realOperator (t / 2) f, S.realOperator (t / 2) f⟫_ℝ *
        Real.sqrt ⟪S.realOperator (t / 2) g, S.realOperator (t / 2) g⟫_ℝ := by
    have h1 := real_inner_le_norm (S.realOperator (t / 2) f) (S.realOperator (t / 2) g)
    rw [← Real.sqrt_sq (norm_nonneg (S.realOperator (t / 2) f)),
      ← Real.sqrt_sq (norm_nonneg (S.realOperator (t / 2) g)),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h1
    exact h1
  have hsf : Real.sqrt ⟪S.realOperator (t / 2) f, S.realOperator (t / 2) f⟫_ℝ ≤
      Real.sqrt M * volume.real (Metric.ball x₀ r) := by
    refine (Real.sqrt_le_sqrt hf_l2).trans_eq ?_
    rw [Real.sqrt_mul hM_nn, Real.sqrt_sq measureReal_nonneg]
  have hsg : Real.sqrt ⟪S.realOperator (t / 2) g, S.realOperator (t / 2) g⟫_ℝ ≤
      Real.sqrt M * volume.real (Metric.ball y₀ r) := by
    refine (Real.sqrt_le_sqrt hg_l2).trans_eq ?_
    rw [Real.sqrt_mul hM_nn, Real.sqrt_sq measureReal_nonneg]
  calc ⟪S.realOperator (t / 2) f, S.realOperator (t / 2) g⟫_ℝ
      ≤ (Real.sqrt M * volume.real (Metric.ball x₀ r)) *
          (Real.sqrt M * volume.real (Metric.ball y₀ r)) :=
        hcs.trans (mul_le_mul hsf hsg (Real.sqrt_nonneg _) (by positivity))
    _ = (Real.sqrt M * Real.sqrt M) *
          volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) := by ring
    _ = M * volume.real (Metric.ball x₀ r) * volume.real (Metric.ball y₀ r) := by
        rw [Real.mul_self_sqrt hM_nn]

end DiagonalUpper

/-! ### 3. Truncated Nonlocal Generator and Integral Gronwall -/

section TruncatedGeneratorAndGronwall

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise truncated nonlocal generator $\mathcal{L}_\rho u(x)$ obtained by restricting the
symmetric second-difference and Hölder first-difference integrals to $\|h\| \le \rho$. -/
noncomputable def truncatedNonlocalGenerator (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * κ x x *
      (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
        (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
    ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
      (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖

lemma truncatedNonlocalGenerator_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    truncatedNonlocalGenerator β α ψ κ ρ u x =
      (1 / 2 : ℝ) * κ x x *
          (∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
            (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
        ∫ h in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ,
          (u (x + h) - u x) * (κ x (x + h) - κ x x) *
            stableLikeRadialProfile β d α ψ ‖h‖ := rfl

/-- Exact decomposition `nonlocalGenerator u x - tail(u)(x) = truncatedNonlocalGenerator ρ u x`
for any bounded measurable `u` satisfying local first- and second-difference bounds at `x`. -/
lemma nonlocalGenerator_sub_tail_eq_truncated (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u)
    {M₀ M₁ M₂ δ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hu_bdd : ∀ y, |u y| ≤ M₀)
    {x : EuclideanSpace ℝ (Fin d)}
    (hu_lip : ∀ h, ‖h‖ < δ → |u (x + h) - u x| ≤ M₁ * ‖h‖)
    (hu_c2 : ∀ h, ‖h‖ < δ → |u (x + h) + u (x - h) - 2 * u x| ≤ M₂ * ‖h‖ ^ 2) :
    nonlocalGenerator β α ψ κ u x -
        ((∫ y, tailJumpKernel β α ψ κ ρ x y * u y) - tailRate β α ψ κ ρ x * u x) =
      truncatedNonlocalGenerator β α ψ κ ρ u x := by
  have hψ := hadm.hasTemperingProfile
  have hκ_has := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
  set δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  obtain ⟨C₂, _, Cρ, _, Ctail, _, hgen_ib⟩ := nonlocalGenerator_integrable_and_bound hadm hκ
  obtain ⟨hF₂_int, hF₁_int, _⟩ := hgen_ib hu_meas hM₀ hM₁ hM₂ hδ'_pos hδ'_le1 hu_bdd
    (fun h hh ↦ hu_lip h (lt_of_lt_of_le hh (min_le_left δ 1)))
    (fun h hh ↦ hu_c2 h (lt_of_lt_of_le hh (min_le_left δ 1)))
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) :=
    (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  -- Step 1: Split both integrals in `nonlocalGenerator` into `B` and `Bᶜ`.
  have hsplit2 := (integral_add_compl hB_meas hF₂_int).symm
  have hsplit1 := (integral_add_compl hB_meas hF₁_int).symm
  -- Step 2: Evaluate the `Bᶜ` part using `h ↦ -h` symmetry.
  obtain ⟨_, _, hcompl⟩ := radialProfile_compl_ball_bound hadm
  have hj_compl_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      stableLikeRadialProfile β d α ψ ‖h‖) Bᶜ volume := by
    have hsub : Bᶜ ⊆ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ :=
      Set.compl_subset_compl.mpr Metric.ball_subset_closedBall
    exact (hcompl hρ).1.mono_set hsub
  have hdiff_compl_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) Bᶜ volume := by
    refine (hj_compl_int.const_mul (2 * M₀)).mono'
      (((hu_meas.comp (measurable_const.add measurable_id)).sub measurable_const).mul
        hj_meas).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
    refine mul_le_mul_of_nonneg_right ?_ (hj_nn h)
    have h1 := hu_bdd (x + h); have h2 := hu_bdd x
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hsymm_compl : ∫ h in Bᶜ, (u (x - h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖ =
      ∫ h in Bᶜ, (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖ := by
    have hpre : Neg.neg ⁻¹' Bᶜ = Bᶜ := by
      ext h; simp [B, Metric.mem_closedBall, dist_zero_right]
    have hmp := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have heq := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (fun h ↦ (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) Bᶜ
    rw [hpre] at heq
    rw [← heq]
    refine setIntegral_congr_fun hB_meas.compl fun h _ ↦ ?_
    simp only [sub_eq_add_neg, norm_neg]
  have hF₂_compl : (1 / 2 : ℝ) * κ x x * (∫ h in Bᶜ,
      (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) =
      ∫ h in Bᶜ, (u (x + h) - u x) * κ x x * stableLikeRadialProfile β d α ψ ‖h‖ := by
    have hneg_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        (u (x - h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) Bᶜ volume := by
      refine (hj_compl_int.const_mul (2 * M₀)).mono'
        (((hu_meas.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
          hj_meas).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hj_nn h)]
      refine mul_le_mul_of_nonneg_right ?_ (hj_nn h)
      have h1 := hu_bdd (x - h); have h2 := hu_bdd x
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
    have hrewrite : ∫ h in Bᶜ,
        (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖ =
        (∫ h in Bᶜ, (u (x + h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) +
          (∫ h in Bᶜ, (u (x - h) - u x) * stableLikeRadialProfile β d α ψ ‖h‖) := by
      rw [← integral_add hdiff_compl_int hneg_int]
      refine setIntegral_congr_fun hB_meas.compl fun h _ ↦ by ring
    rw [hrewrite, hsymm_compl, ← two_mul, ← mul_assoc,
      show (1 / 2 : ℝ) * κ x x * 2 = κ x x by ring, ← integral_const_mul]
    refine setIntegral_congr_fun hB_meas.compl fun h _ ↦ by ring
  have hcomb_compl :
      (∫ h in Bᶜ, (u (x + h) - u x) * κ x x * stableLikeRadialProfile β d α ψ ‖h‖) +
        (∫ h in Bᶜ, (u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖) =
      ∫ h in Bᶜ, (u (x + h) - u x) * stableLikeJumpKernel β α ψ κ x (x + h) := by
    have hint_a : IntegrableOn (fun h ↦ (u (x + h) - u x) * κ x x *
        stableLikeRadialProfile β d α ψ ‖h‖) Bᶜ volume :=
      (hdiff_compl_int.const_mul (κ x x)).congr (ae_of_all _ fun h ↦ by dsimp only; ring)
    rw [← integral_add hint_a hF₁_int.integrableOn]
    refine setIntegral_congr_fun hB_meas.compl fun h _ ↦ ?_
    rw [stableLikeJumpKernel_apply]
    have hnorm : ‖x - (x + h)‖ = ‖h‖ := by
      rw [show x - (x + h) = -h by abel, norm_neg]
    rw [hnorm]; ring
  -- Step 3: Match `∫ h in Bᶜ, (u (x + h) - u x) * J(x, x + h)` with the tail operator.
  have htail_eq : (∫ y, tailJumpKernel β α ψ κ ρ x y * u y) - tailRate β α ψ κ ρ x * u x =
      ∫ h in Bᶜ, (u (x + h) - u x) * stableLikeJumpKernel β α ψ κ x (x + h) := by
    have hpre : (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) ⁻¹' {y | ρ < ‖x - y‖} = Bᶜ := by
      ext h
      simp only [Set.mem_preimage, Set.mem_ofPred, Set.mem_compl_iff, B, Metric.mem_closedBall,
        dist_zero_right, not_le]
      rw [show x - (x + h) = -h by abel, norm_neg]
    have hJ_int : IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y)
        {y | ρ < ‖x - y‖} volume := by
      have h1 : IntegrableOn (fun h ↦ stableLikeJumpKernel β α ψ κ x (x + h)) Bᶜ volume := by
        have hJ_eq : (fun h : EuclideanSpace ℝ (Fin d) ↦ stableLikeJumpKernel β α ψ κ x (x + h)) =
            fun h ↦ κ x (x + h) * stableLikeRadialProfile β d α ψ ‖h‖ := by
          ext h
          rw [stableLikeJumpKernel_apply, show x - (x + h) = -h by abel, norm_neg]
        rw [hJ_eq]
        refine (hj_compl_int.const_mul L₃).mono'
          ((hκ.measurable_uncurry.comp (measurable_const.prodMk
            (measurable_const.add measurable_id))).mul hj_meas).aestronglyMeasurable
          (ae_of_all _ fun h ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hκ.nonneg _ _) (hj_nn h))]
        exact mul_le_mul_of_nonneg_right (hκ.le_upper _ _) (hj_nn h)
      have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x
      rw [← hpre] at h1
      exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft x)).mp h1
    have hmeas_set : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ρ < ‖x - y‖} :=
      measurableSet_lt measurable_const (continuous_const.sub continuous_id).norm.measurable
    have hK_eq : ∫ y, tailJumpKernel β α ψ κ ρ x y * u y =
        ∫ y in {y | ρ < ‖x - y‖}, stableLikeJumpKernel β α ψ κ x y * u y := by
      rw [← integral_indicator hmeas_set]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [tailJumpKernel_def]
      by_cases hy : ρ < ‖x - y‖
      · simp [hy]
      · simp [hy]
    have hR_eq : tailRate β α ψ κ ρ x * u x =
        ∫ y in {y | ρ < ‖x - y‖}, stableLikeJumpKernel β α ψ κ x y * u x := by
      rw [tailRate_def, ← integral_mul_const, ← integral_indicator hmeas_set]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [tailJumpKernel_def]
      by_cases hy : ρ < ‖x - y‖
      · simp [hy]
      · simp [hy]
    have hJu_int : IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y * u y)
        {y | ρ < ‖x - y‖} volume := by
      refine (hJ_int.const_mul M₀).mono'
        ((hJ_int.aestronglyMeasurable).mul hu_meas.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (stableLikeJumpKernel_nonneg hψ hκ_has x y), mul_comm M₀]
      exact mul_le_mul_of_nonneg_left (hu_bdd y) (stableLikeJumpKernel_nonneg hψ hκ_has x y)
    rw [hK_eq, hR_eq, ← integral_sub hJu_int (hJ_int.mul_const (u x))]
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x
    rw [← hpre, hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x)
      (fun y ↦ (u y - u x) * stableLikeJumpKernel β α ψ κ x y)]
    refine setIntegral_congr_fun hmeas_set fun y _ ↦ by ring
  rw [nonlocalGenerator_def, truncatedNonlocalGenerator_def, hsplit2, hsplit1, htail_eq]
  linarith [hF₂_compl, hcomb_compl]

/-- Green's identity for the truncated generator `truncatedGenerator hsys hρ`:
`⟪truncatedGenerator hsys hρ v, u⟫_ℝ = ∫ x, v x * truncatedNonlocalGenerator β α ψ κ ρ u x`
for `v ∈ D(A^{(ρ)}) ∩ L¹` and bounded `u ∈ ℱ(ℝ^d) ∩ L²` with uniform `C²` difference bounds. -/
theorem inner_truncatedGenerator_eq_integral_truncatedNonlocalGenerator
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {ρ : ℝ} (hρ : 0 < ρ)
    (v : (truncatedGenerator hsys hρ).domain)
    (hv_int : Integrable ((v : Lp ℝ 2 (volume.restrict Set.univ)) :
      EuclideanSpace ℝ (Fin d) → ℝ) volume)
    {u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_dom : u₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    (hu₀_ae : u₀ =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    {M₀ M₁ M₂ δ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hδ : 0 < δ)
    (hu_bdd : ∀ y, |u₀ y| ≤ M₀)
    (hu_lip : ∀ x h, ‖h‖ < δ → |u₀ (x + h) - u₀ x| ≤ M₁ * ‖h‖)
    (hu_c2 : ∀ x h, ‖h‖ < δ → |u₀ (x + h) + u₀ (x - h) - 2 * u₀ x| ≤ M₂ * ‖h‖ ^ 2) :
    ⟪truncatedGenerator hsys hρ v, u⟫_ℝ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((v : Lp ℝ 2 (volume.restrict Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) x *
          truncatedNonlocalGenerator β α ψ κ ρ u₀ x := by
  let S := killedSemigroup hsys isOpen_univ
  have hsymm := killedSemigroup_inner_comm hsys isOpen_univ
  have hv_mem : (v : Lp ℝ 2 (volume.restrict Set.univ)) ∈
      S.toStronglyContinuousSemigroup.generator.domain := by
    simpa only [truncatedGenerator_domain] using v.2
  have hv_dom : (v : Lp ℝ 2 (volume.restrict Set.univ)) ∈ semigroupFormDom S :=
    (mem_semigroupFormDom_of_mem_generator hsymm ⟨v.1, hv_mem⟩).1
  have hu_dom : u ∈ semigroupFormDom S :=
    (semigroupFormDom_ambient_iff hsys hu₀_dom.1 hu₀_ae).mpr hu₀_dom
  have hv_mem2 : MemLp ((v : Lp ℝ 2 (volume.restrict Set.univ)) :
      EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
    simpa only [Measure.restrict_univ] using Lp.memLp v.1
  let v₀ := hv_mem2.aestronglyMeasurable.mk (v.1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hv₀_meas : Measurable v₀ := hv_mem2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv₀_ae : v₀ =ᵐ[volume] (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hv_mem2.aestronglyMeasurable.ae_eq_mk.symm
  have hv₀_dom := (semigroupFormDom_ambient_iff hsys hv₀_meas hv₀_ae).mp hv_dom
  have hv₀_int : Integrable v₀ volume := hv_int.congr hv₀_ae.symm
  -- Full generator term via `half_dirichletForm_eq_neg_integral_nonlocalGenerator`.
  have hgen_full : ⟪S.toStronglyContinuousSemigroup.generator ⟨v.1, hv_mem⟩, u⟫_ℝ =
      ∫ x, v₀ x * nonlocalGenerator β α ψ κ u₀ x := by
    have h1 := semigroupFormBilin_eq_neg_inner_generator hsymm ⟨v.1, hv_mem⟩ hu_dom
    have h2 := semigroupFormBilin_ambient_eq hsys hv_dom hu_dom hv₀_meas hu₀_dom.1 hv₀_ae hu₀_ae
    have hcomm : nonlocalEuclideanDirichletForm β α ψ κ Set.univ v₀ u₀ =
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ v₀ := by
      simp only [nonlocalEuclideanDirichletForm_def]
      congr 1; ext x; congr 1; ext y; ring
    have hgreen := half_dirichletForm_eq_neg_integral_nonlocalGenerator hsys.admissible
      hu₀_dom hv₀_dom hv₀_int (S := Set.univ) (fun _ h ↦ (h trivial).elim)
      hM₀ hM₁ hM₂ hδ hu_bdd (fun x _ ↦ hu_lip x) (fun x _ ↦ hu_c2 x)
    linarith
  -- Tail operator term via `inner_tailJumpOp_comm` and `coeFn_tailJumpOp`.
  have htail_ae : (tailJumpOp hsys.admissible hρ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ (∫ y, tailJumpKernel β α ψ κ ρ x y * u₀ y) -
        tailRate β α ψ κ ρ x * u₀ x := by
    filter_upwards [coeFn_tailJumpOp hsys.admissible hρ u, hu₀_ae] with x h2 hu1
    rw [h2, ← hu1]
    congr 1
    exact integral_congr_ae (hu₀_ae.mono fun y hy ↦ by dsimp only; rw [← hy])
  have htail_term : ⟪tailJumpOp hsys.admissible hρ v.1, u⟫_ℝ =
      ∫ x, v₀ x * ((∫ y, tailJumpKernel β α ψ κ ρ x y * u₀ y) -
        tailRate β α ψ κ ρ x * u₀ x) := by
    rw [inner_tailJumpOp_comm hsys.admissible hρ, L2.inner_def, setIntegral_univ]
    refine integral_congr_ae ?_
    filter_upwards [hv₀_ae, htail_ae] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, ← h1, h2]
  -- Integrability of both products `v₀ * L u₀` and `v₀ * tail(u₀)` so `integral_sub` applies.
  have hψ := hsys.admissible.hasTemperingProfile
  have hκ_has := hsys.admissible.hasEllipticHolderJumpCoeff
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hκ_has
  have hgen_int : Integrable (fun x ↦ v₀ x * nonlocalGenerator β α ψ κ u₀ x) volume := by
    set δ' : ℝ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
    obtain ⟨C₂, _, Cρ, _, Ctail, _, hgen_ib⟩ :=
      nonlocalGenerator_integrable_and_bound hsys.admissible hκ
    set B_gen : ℝ :=
      (1 / 2 : ℝ) * L₃ * (M₂ * C₂ * δ' ^ (2 - α) + 4 * M₀ * Ctail * δ' ^ (-α)) +
        (M₁ * L₄ * Cρ * δ' ^ (1 + ρ_κ - α) + 4 * M₀ * L₃ * Ctail * δ' ^ (-α))
    have hj_meas : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
        stableLikeRadialProfile β d α ψ ‖h‖) :=
      (measurable_stableLikeRadialProfile d α hψ).comp continuous_norm.measurable
    have hgen_meas : Measurable (nonlocalGenerator β α ψ κ u₀) := by
      have hsm2 : StronglyMeasurable
          (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦
            (u₀ (x + h) + u₀ (x - h) - 2 * u₀ x) *
              stableLikeRadialProfile β d α ψ ‖h‖) :=
        ((((hu₀_dom.1.comp (measurable_fst.add measurable_snd)).add
          (hu₀_dom.1.comp (measurable_fst.sub measurable_snd))).sub
          (measurable_const.mul (hu₀_dom.1.comp measurable_fst))).mul
          (hj_meas.comp measurable_snd)).stronglyMeasurable
      have hsm1 : StronglyMeasurable
          (Function.uncurry fun x h : EuclideanSpace ℝ (Fin d) ↦
            (u₀ (x + h) - u₀ x) * (κ x (x + h) - κ x x) *
              stableLikeRadialProfile β d α ψ ‖h‖) :=
        ((((hu₀_dom.1.comp (measurable_fst.add measurable_snd)).sub
          (hu₀_dom.1.comp measurable_fst)).mul
          ((hκ.measurable_uncurry.comp (measurable_fst.prodMk
            (measurable_fst.add measurable_snd))).sub
            (hκ.measurable_uncurry.comp (measurable_fst.prodMk measurable_fst)))).mul
          (hj_meas.comp measurable_snd)).stronglyMeasurable
      have hdiag : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ κ x x) :=
        hκ.measurable_uncurry.comp (measurable_id.prodMk measurable_id)
      have heq : nonlocalGenerator β α ψ κ u₀ = fun x ↦
          (1 / 2 : ℝ) * κ x x *
            (∫ h, (u₀ (x + h) + u₀ (x - h) - 2 * u₀ x) *
              stableLikeRadialProfile β d α ψ ‖h‖) +
          ∫ h, (u₀ (x + h) - u₀ x) * (κ x (x + h) - κ x x) *
            stableLikeRadialProfile β d α ψ ‖h‖ := by
        ext x; exact nonlocalGenerator_def β α ψ κ u₀ x
      rw [heq]
      exact ((measurable_const.mul hdiag).mul hsm2.integral_prod_right.measurable).add
        hsm1.integral_prod_right.measurable
    refine (hv₀_int.norm.const_mul B_gen).mono'
      (hv₀_meas.mul hgen_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hbd := (hgen_ib hu₀_dom.1 hM₀ hM₁ hM₂ hδ'_pos hδ'_le1 hu_bdd
      (fun h hh ↦ hu_lip x h (lt_of_lt_of_le hh (min_le_left δ 1)))
      (fun h hh ↦ hu_c2 x h (lt_of_lt_of_le hh (min_le_left δ 1)))).2.2
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B_gen]
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have htail_int : Integrable (fun x ↦ v₀ x *
      ((∫ y, tailJumpKernel β α ψ κ ρ x y * u₀ y) - tailRate β α ψ κ ρ x * u₀ x)) volume := by
    have htail_mem2 : MemLp (tailJumpOp hsys.admissible hρ u : EuclideanSpace ℝ (Fin d) → ℝ)
        2 volume := by
      simpa only [Measure.restrict_univ] using Lp.memLp (tailJumpOp hsys.admissible hρ u)
    have hprod_int : Integrable (fun x ↦ v₀ x *
        (tailJumpOp hsys.admissible hρ u : EuclideanSpace ℝ (Fin d) → ℝ) x) volume :=
      (hv_mem2.ae_eq hv₀_ae.symm).integrable_mul htail_mem2
    exact hprod_int.congr (htail_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  -- Combine via `truncatedGenerator_apply` and `nonlocalGenerator_sub_tail_eq_truncated`.
  rw [truncatedGenerator_apply, inner_add_left, inner_neg_left, hgen_full, htail_term,
    ← sub_eq_neg_add, ← integral_sub hgen_int htail_int]
  refine integral_congr_ae (hv₀_ae.mono fun x hx ↦ ?_)
  dsimp only
  rw [← hx, ← mul_sub]
  congr 1
  exact nonlocalGenerator_sub_tail_eq_truncated hsys.admissible hρ hu₀_dom.1
    hM₀ hM₁ hM₂ hδ hu_bdd (hu_lip x) (hu_c2 x)

/-- Elementary iterative integral Gronwall lemma on `[0, T]`: if `I : ℝ → ℝ` is measurable,
nonnegative, bounded above by `B` on `[0, T]`, and satisfies
`I t ≤ I₀ + M * ∫ s in Ioc 0 t, I s` for all `t ∈ [0, T]` (with `M ≥ 0`), then
`I t ≤ I₀ * Real.exp (M * t)` for all `t ∈ [0, T]`. -/
theorem integral_gronwall_le {T I₀ M B : ℝ} (hM : 0 ≤ M)
    {I : ℝ → ℝ} (hI_meas : Measurable I)
    (hI_nn : ∀ t ∈ Icc 0 T, 0 ≤ I t) (hI_bdd : ∀ t ∈ Icc 0 T, I t ≤ B)
    (hgron : ∀ t ∈ Icc 0 T, I t ≤ I₀ + M * ∫ s in Ioc 0 t, I s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    I t ≤ I₀ * Real.exp (M * t) := by
  have hI_int : ∀ r ∈ Icc 0 T, IntegrableOn I (Ioc 0 r) volume := fun r hr ↦ by
    refine (integrableOn_const (s := Ioc 0 r) (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
      hI_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
    rw [Real.norm_of_nonneg (hI_nn s hs_mem)]
    exact hI_bdd s hs_mem
  have hpow_int : ∀ (k : ℕ) (r : ℝ), 0 ≤ r →
      ∫ s in Ioc 0 r, s ^ k = r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := fun k r hr ↦ by
    rw [← intervalIntegral.integral_of_le hr, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, Nat.cast_add, Nat.cast_one]
  have hiter : ∀ N : ℕ, ∀ r ∈ Icc 0 T,
      I r ≤ I₀ * (∑ k ∈ Finset.range N, (M * r) ^ k / (k.factorial : ℝ)) +
        B * ((M * r) ^ N / (N.factorial : ℝ)) := by
    intro N
    induction N with
    | zero =>
      intro r hr
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, mul_one]
      exact hI_bdd r hr
    | succ N ih =>
      intro r hr
      have hint_rhs : IntegrableOn (fun s ↦
          I₀ * (∑ k ∈ Finset.range N, (M * s) ^ k / (k.factorial : ℝ)) +
            B * ((M * s) ^ N / (N.factorial : ℝ))) (Ioc 0 r) volume := by
        have hcont : Continuous (fun s : ℝ ↦
            I₀ * (∑ k ∈ Finset.range N, (M * s) ^ k / (k.factorial : ℝ)) +
              B * ((M * s) ^ N / (N.factorial : ℝ))) := by fun_prop
        exact (hcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on (hI_int r hr) hint_rhs measurableSet_Ioc
        fun s hs ↦ ih s ⟨hs.1.le, hs.2.trans hr.2⟩
      have hsum_int : ∀ m : ℕ, ∫ s in Ioc 0 r,
          (∑ k ∈ Finset.range m, (M * s) ^ k / (k.factorial : ℝ)) =
          ∑ k ∈ Finset.range m, M ^ k / (k.factorial : ℝ) *
            (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 : IntegrableOn (fun s ↦
              ∑ k ∈ Finset.range m, (M * s) ^ k / (k.factorial : ℝ)) (Ioc 0 r) volume := by
            have hc : Continuous (fun s : ℝ ↦
                ∑ k ∈ Finset.range m, (M * s) ^ k / (k.factorial : ℝ)) := by fun_prop
            exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
          have h2 : IntegrableOn (fun s ↦ (M * s) ^ m / (m.factorial : ℝ))
              (Ioc 0 r) volume := by
            have hc : Continuous (fun s : ℝ ↦ (M * s) ^ m / (m.factorial : ℝ)) := by fun_prop
            exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
          have heq : (fun s : ℝ ↦ ∑ k ∈ Finset.range (m + 1), (M * s) ^ k / (k.factorial : ℝ)) =
              fun s ↦ (∑ k ∈ Finset.range m, (M * s) ^ k / (k.factorial : ℝ)) +
                (M * s) ^ m / (m.factorial : ℝ) := by
            ext s; exact Finset.sum_range_succ _ m
          rw [heq, integral_add h1 h2, ihm, Finset.sum_range_succ]
          congr 1
          have hrew : (fun s : ℝ ↦ (M * s) ^ m / (m.factorial : ℝ)) =
              fun s ↦ (M ^ m / (m.factorial : ℝ)) * s ^ m := by
            ext s; rw [mul_pow]; ring
          rw [hrew, integral_const_mul, hpow_int m r hr.1]
      have hterm1 : ∫ s in Ioc 0 r,
          I₀ * (∑ k ∈ Finset.range N, (M * s) ^ k / (k.factorial : ℝ)) =
          I₀ * ∑ k ∈ Finset.range N, M ^ k / (k.factorial : ℝ) *
            (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        rw [integral_const_mul, hsum_int N]
      have hterm2 : ∫ s in Ioc 0 r, B * ((M * s) ^ N / (N.factorial : ℝ)) =
          B * (M ^ N / (N.factorial : ℝ) * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ))) := by
        have hrew : (fun s : ℝ ↦ B * ((M * s) ^ N / (N.factorial : ℝ))) =
            fun s ↦ (B * (M ^ N / (N.factorial : ℝ))) * s ^ N := by
          ext s; rw [mul_pow]; ring
        rw [hrew, integral_const_mul, hpow_int N r hr.1]; ring
      have hint_add : ∫ s in Ioc 0 r,
          (I₀ * (∑ k ∈ Finset.range N, (M * s) ^ k / (k.factorial : ℝ)) +
            B * ((M * s) ^ N / (N.factorial : ℝ))) =
          I₀ * (∑ k ∈ Finset.range N, M ^ k / (k.factorial : ℝ) *
              (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) +
            B * (M ^ N / (N.factorial : ℝ) * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ))) := by
        have h1 : IntegrableOn (fun s ↦ I₀ *
            ∑ k ∈ Finset.range N, (M * s) ^ k / (k.factorial : ℝ)) (Ioc 0 r) volume := by
          have hc : Continuous (fun s : ℝ ↦ I₀ *
              ∑ k ∈ Finset.range N, (M * s) ^ k / (k.factorial : ℝ)) := by fun_prop
          exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        have h2 : IntegrableOn (fun s ↦ B * ((M * s) ^ N / (N.factorial : ℝ)))
            (Ioc 0 r) volume := by
          have hc : Continuous (fun s : ℝ ↦ B * ((M * s) ^ N / (N.factorial : ℝ))) := by fun_prop
          exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
        rw [integral_add h1 h2, hterm1, hterm2]
      have hstep : I r ≤ I₀ + M * ∫ s in Ioc 0 r,
          (I₀ * (∑ k ∈ Finset.range N, (M * s) ^ k / (k.factorial : ℝ)) +
            B * ((M * s) ^ N / (N.factorial : ℝ))) := by
        linarith [hgron r hr, mul_le_mul_of_nonneg_left hmono hM]
      rw [hint_add] at hstep
      refine hstep.trans_eq ?_
      have hsum_shift : 1 + M * ∑ k ∈ Finset.range N,
          M ^ k / (k.factorial : ℝ) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (N + 1), (M * r) ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ', pow_succ']
        have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hfk, hk1]
      have hrem : M * (B * (M ^ N / (N.factorial : ℝ) * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ)))) =
          B * ((M * r) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ', pow_succ']
        have hfN : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        field_simp [hfN, hN1]
      calc I₀ + M * (I₀ * ∑ k ∈ Finset.range N,
              M ^ k / (k.factorial : ℝ) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
            B * (M ^ N / (N.factorial : ℝ) * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ))))
          = I₀ * (1 + M * ∑ k ∈ Finset.range N,
              M ^ k / (k.factorial : ℝ) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) +
            M * (B * (M ^ N / (N.factorial : ℝ) * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ)))) := by ring
        _ = I₀ * (∑ k ∈ Finset.range (N + 1), (M * r) ^ k / (k.factorial : ℝ)) +
            B * ((M * r) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by rw [hsum_shift, hrem]
  have hhasSum : HasSum (fun n : ℕ ↦ (M * t) ^ n / (n ! : ℝ)) (Real.exp (M * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (M * t)
  have hsum_lim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (M * t) ^ k / (k.factorial : ℝ))
      atTop (nhds (Real.exp (M * t))) := hhasSum.tendsto_sum_nat
  have hrem_lim : Tendsto (fun N ↦ (M * t) ^ N / (N.factorial : ℝ)) atTop (nhds 0) :=
    hhasSum.summable.tendsto_atTop_zero
  have hlim : Tendsto (fun N ↦
      I₀ * (∑ k ∈ Finset.range N, (M * t) ^ k / (k.factorial : ℝ)) +
        B * ((M * t) ^ N / (N.factorial : ℝ))) atTop
      (nhds (I₀ * Real.exp (M * t) + B * 0)) :=
    (hsum_lim.const_mul I₀).add (hrem_lim.const_mul B)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun N ↦ hiter N t ht)

end TruncatedGeneratorAndGronwall

end ProbabilityTheory
