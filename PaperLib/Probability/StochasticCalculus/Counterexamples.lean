module

public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Canonical Counterexamples in Stochastic Calculus and Martingale Theory

This module collects three classical counterexamples separating fundamental concepts of
martingale theory and stochastic calculus:

1. **Identical quadratic variation does not determine the law of a continuous martingale**
   (Shreve, *Stochastic Calculus for Finance II*; Karatzas–Shreve, *Brownian Motion and
   Stochastic Calculus*): on Wiener space, we construct genuine nonconstant continuous
   martingales `M` and `N = -M` starting at `M 0 = N 0 = 0` that share the exact same
   predictable quadratic variation `IsPredictableQuadVar ℱ P M A` and
   `IsPredictableQuadVar ℱ P N A`, yet have distinct marginal laws at time `2` (proved via
   third moments: `∫ M_2^3 > 0 > ∫ N_2^3`) and hence distinct path laws.
2. **Finite `BMO` norm does not imply uniform `L^∞` boundedness** (Protter, *Stochastic
   Integration and Differential Equations*): on the geometric probability space over `ℕ`,
   we construct a discrete-time martingale satisfying `HasBoundedBMO ℱ P M 3` whose sample
   values are unbounded in `L^∞(P)`.
3. **A martingale need not be a Markov process** (Shreve, *Stochastic Calculus for Finance I*):
   on the uniform probability space `Bool × Bool`, we construct a discrete-time martingale that
   fails the Markov property `IsDiscreteMarkov ℱ P X`.

## Main declarations

* `ProbabilityTheory.exists_continuous_martingales_eq_predictableQuadVar_ne_law`: genuine
  Wiener-space continuous martingales `M, N` with `M 0 = N 0 = 0`, identical predictable
  quadratic variation `A`, and `Measure.map (M 2) P ≠ Measure.map (N 2) P` (as well as
  distinct path laws).
* `ProbabilityTheory.HasBoundedBMO`, `ProbabilityTheory.hasBoundedBMO_iff`,
  `ProbabilityTheory.hasBoundedBMO_of_ae_bdd`: discrete-time `BMO₁` martingale oscillation bound.
* `ProbabilityTheory.exists_martingale_finite_bmo_not_uniformly_bounded`: Protter's geometric
  `BMO` martingale witness (`C = 3`, unbounded in `L^∞`, and failing `C = 0`).
* `ProbabilityTheory.IsDiscreteMarkov`, `ProbabilityTheory.isDiscreteMarkov_iff`,
  `ProbabilityTheory.isDiscreteMarkov_of_eq_comap`: discrete-time filtered Markov property.
* `ProbabilityTheory.exists_martingale_not_isDiscreteMarkov`: Shreve's non-Markov martingale
  counterexample on `Bool × Bool`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Part 1: Identical quadratic variation with distinct laws (Shreve) -/

section IdenticalQuadVarDistinctLaw

private lemma integral_odd_pow_three_gaussianReal :
    ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
  have hlaw : gaussianReal 0 1 = Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 1) := by
    have h := gaussianReal_map_const_mul (-1 : ℝ) (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    have h1 : (fun x : ℝ ↦ (-1 : ℝ) * x) = fun x ↦ -x := by ext x; ring
    rw [h1] at h
    convert h.symm using 2
    · norm_num
    · ext; norm_num
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 3)
      (Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 1)) :=
    (continuous_pow 3).aestronglyMeasurable
  have heq : ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1) = ∫ x : ℝ, (-x) ^ 3 ∂(gaussianReal 0 1) := by
    conv_lhs => rw [hlaw]
    exact integral_map (measurable_neg.aemeasurable) hmeas
  have hneg : ∫ x : ℝ, (-x) ^ 3 ∂(gaussianReal 0 1) = -∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1) := by
    simp_rw [show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) from fun x ↦ by ring, integral_neg]
  linarith

private lemma integral_pos_part_gaussianReal_pos :
    0 < ∫ x : ℝ, (Ioi (0 : ℝ)).indicator (fun y ↦ y) x ∂(gaussianReal 0 1) := by
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun y ↦ y)
  have hg_int : Integrable g (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.indicator measurableSet_Ioi
  have hdens : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hlow : (1 : ℝ) * (gaussianReal 0 1).real (Ioo 1 2) ≤ ∫ x, g x ∂(gaussianReal 0 1) := by
    calc (1 : ℝ) * (gaussianReal 0 1).real (Ioo 1 2)
        = ∫ _ in Ioo (1 : ℝ) 2, (1 : ℝ) ∂(gaussianReal 0 1) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Ioo (1 : ℝ) 2, g x ∂(gaussianReal 0 1) := by
          refine setIntegral_mono_on (integrableOn_const) hg_int.integrableOn measurableSet_Ioo
            fun x hx ↦ ?_
          dsimp only [g]
          rw [indicator_of_mem (show (0 : ℝ) < x by linarith [hx.1])]
          exact hx.1.le
      _ ≤ ∫ x, g x ∂(gaussianReal 0 1) :=
          setIntegral_le_integral hg_int (.of_forall fun x ↦ by
            change 0 ≤ g x
            dsimp only [g]
            by_cases hx : x ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem hx]; exact hx.le
            · rw [indicator_of_notMem hx])
  have hpos_meas : 0 < (gaussianReal 0 1).real (Ioo 1 2) := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [hdens, withDensity_apply _ measurableSet_Ioo]
    intro h0
    have hae := (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp h0
    have hpos_ae : ∀ᵐ x ∂volume.restrict (Ioo (1 : ℝ) 2), 0 < gaussianPDF 0 1 x :=
      .of_forall fun x ↦ gaussianPDF_pos 0 one_ne_zero x
    have hcontra : ∀ᵐ x ∂volume.restrict (Ioo (1 : ℝ) 2), False := by
      filter_upwards [hae, hpos_ae] with x hx0 hxp using (hx0 ▸ hxp).false
    rw [ae_iff] at hcontra
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hcontra
    rw [Real.volume_Ioo] at hcontra
    norm_num at hcontra
  linarith

/-- For independent standard normals `X, Y`, the skewed combination `X + 1_{X > 0} · Y` has
strictly positive third moment `3 · E[X · 1_{X > 0}] > 0`. -/
private lemma integral_skew_gaussian_cube_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX_law : HasLaw X (gaussianReal 0 1) P) (hY_law : HasLaw Y (gaussianReal 0 1) P)
    (hXY_indep : IndepFun X Y P) :
    0 < ∫ ω, (X ω + ((Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (X ω)) * Y ω) ^ 3 ∂P := by
  let indPos : Ω → ℝ := (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ∘ X
  have hmeas_ind : Measurable ((Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ioi
  have hindPos_bdd (ω : Ω) : ‖indPos ω‖ ≤ 1 := by
    dsimp only [indPos, Function.comp_def]
    by_cases h : X ω ∈ Ioi (0 : ℝ) <;> simp [h]
  have hindPos_lp (p : ℝ≥0∞) : MemLp indPos p P :=
    MemLp.of_bound (hmeas_ind.comp_aemeasurable hX_law.aemeasurable).aestronglyMeasurable 1
      (.of_forall hindPos_bdd)
  have hX_lp (k : ℕ) : MemLp X k P := hX_law.memLp (memLp_id_gaussianReal k)
  have hY_lp (k : ℕ) : MemLp Y k P := hY_law.memLp (memLp_id_gaussianReal k)
  have hX_int3 : Integrable (fun ω ↦ X ω ^ 3) P :=
    ((hX_lp 3).integrable_norm_pow (by norm_num)).mono'
      (hX_law.aemeasurable.pow_const 3).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
  have hY_int1 : Integrable Y P := (hY_law.memLp (memLp_id_gaussianReal 1)).integrable le_rfl
  have hY_int2 : Integrable (fun ω ↦ Y ω ^ 2) P := (hY_lp 2).integrable_sq
  have hY_int3 : Integrable (fun ω ↦ Y ω ^ 3) P :=
    ((hY_lp 3).integrable_norm_pow (by norm_num)).mono'
      (hY_law.aemeasurable.pow_const 3).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
  have hEY1 : ∫ ω, Y ω ∂P = 0 := by
    have h := hY_law.integral_comp (f := id) continuous_id.aestronglyMeasurable
    simpa only [Function.comp_def, id_eq, integral_id_gaussianReal] using h
  have hEY2 : ∫ ω, Y ω ^ 2 ∂P = 1 := by
    have h := hY_law.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral (by fun_prop)] at hvar
    simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
    simpa only [Function.comp_def] using h.trans hvar
  have hEX3 : ∫ ω, X ω ^ 3 ∂P = 0 := by
    have h := hX_law.integral_comp (f := fun x : ℝ ↦ x ^ 3) (continuous_pow 3).aestronglyMeasurable
    simpa only [Function.comp_def] using h.trans integral_odd_pow_three_gaussianReal
  have hEY3 : ∫ ω, Y ω ^ 3 ∂P = 0 := by
    have h := hY_law.integral_comp (f := fun x : ℝ ↦ x ^ 3) (continuous_pow 3).aestronglyMeasurable
    simpa only [Function.comp_def] using h.trans integral_odd_pow_three_gaussianReal
  have hEXpos : 0 < ∫ ω, X ω * indPos ω ∂P := by
    have heq : (fun ω ↦ X ω * indPos ω) =
        (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ y) x) ∘ X := by
      ext ω
      dsimp only [indPos, Function.comp_def]
      by_cases h : X ω ∈ Ioi (0 : ℝ) <;> simp [h]
    have hcomp := hX_law.integral_comp (f := (Ioi (0 : ℝ)).indicator (fun y ↦ y))
      (continuous_id.aestronglyMeasurable.indicator measurableSet_Ioi)
    rw [heq]
    simpa only [Function.comp_def] using hcomp.symm ▸ integral_pos_part_gaussianReal_pos
  have hindPos_sq (ω : Ω) : indPos ω ^ 2 = indPos ω := by
    dsimp only [indPos, Function.comp_def]
    by_cases h : X ω ∈ Ioi (0 : ℝ) <;> simp [h]
  have hindPos_cube (ω : Ω) : indPos ω ^ 3 = indPos ω := by
    dsimp only [indPos, Function.comp_def]
    by_cases h : X ω ∈ Ioi (0 : ℝ) <;> simp [h]
  have hcube_exp (ω : Ω) : (X ω + indPos ω * Y ω) ^ 3 =
      X ω ^ 3 + 3 * ((X ω ^ 2 * indPos ω) * Y ω) +
        3 * ((X ω * indPos ω) * Y ω ^ 2) + indPos ω * Y ω ^ 3 := by
    have h2 := hindPos_sq ω
    have h3 := hindPos_cube ω
    calc (X ω + indPos ω * Y ω) ^ 3
        = X ω ^ 3 + 3 * (X ω ^ 2 * indPos ω * Y ω) +
            3 * (X ω * indPos ω ^ 2 * Y ω ^ 2) + indPos ω ^ 3 * Y ω ^ 3 := by ring
      _ = X ω ^ 3 + 3 * ((X ω ^ 2 * indPos ω) * Y ω) +
            3 * ((X ω * indPos ω) * Y ω ^ 2) + indPos ω * Y ω ^ 3 := by rw [h2, h3]
  have hI1 : IndepFun (fun ω ↦ X ω ^ 2 * indPos ω) Y P :=
    hXY_indep.comp ((measurable_id.pow_const 2).mul hmeas_ind) measurable_id
  have hI2 : IndepFun (fun ω ↦ X ω * indPos ω) (fun ω ↦ Y ω ^ 2) P :=
    hXY_indep.comp (measurable_id.mul hmeas_ind) (measurable_id.pow_const 2)
  have hI3 : IndepFun indPos (fun ω ↦ Y ω ^ 3) P :=
    hXY_indep.comp hmeas_ind (measurable_id.pow_const 3)
  have hX2ind_int : Integrable (fun ω ↦ X ω ^ 2 * indPos ω) P :=
    (((hX_lp 2).integrable_sq).bdd_mul (hindPos_lp 1).aestronglyMeasurable
      (.of_forall hindPos_bdd)).congr (.of_forall fun ω ↦ mul_comm _ _)
  have hX1ind_int : Integrable (fun ω ↦ X ω * indPos ω) P :=
    (((hX_law.memLp (memLp_id_gaussianReal 1)).integrable le_rfl).bdd_mul
      (hindPos_lp 1).aestronglyMeasurable (.of_forall hindPos_bdd)).congr
      (.of_forall fun ω ↦ mul_comm _ _)
  have hT1_int : Integrable (fun ω ↦ (X ω ^ 2 * indPos ω) * Y ω) P :=
    hI1.integrable_mul hX2ind_int hY_int1
  have hT2_int : Integrable (fun ω ↦ (X ω * indPos ω) * Y ω ^ 2) P :=
    hI2.integrable_mul hX1ind_int hY_int2
  have hT3_int : Integrable (fun ω ↦ indPos ω * Y ω ^ 3) P :=
    hI3.integrable_mul ((hindPos_lp 1).integrable le_rfl) hY_int3
  change 0 < ∫ ω, (X ω + indPos ω * Y ω) ^ 3 ∂P
  simp_rw [hcube_exp]
  have h12 : Integrable (fun ω ↦ X ω ^ 3 + 3 * ((X ω ^ 2 * indPos ω) * Y ω)) P :=
    hX_int3.add (hT1_int.const_mul 3)
  have h123 : Integrable (fun ω ↦ X ω ^ 3 + 3 * ((X ω ^ 2 * indPos ω) * Y ω) +
      3 * ((X ω * indPos ω) * Y ω ^ 2)) P := h12.add (hT2_int.const_mul 3)
  rw [integral_add h123 hT3_int, integral_add h12 (hT2_int.const_mul 3),
    integral_add hX_int3 (hT1_int.const_mul 3),
    integral_const_mul, integral_const_mul,
    hI1.integral_fun_mul_eq_mul_integral hX2ind_int.aestronglyMeasurable
      hY_int1.aestronglyMeasurable,
    hI2.integral_fun_mul_eq_mul_integral hX1ind_int.aestronglyMeasurable
      hY_int2.aestronglyMeasurable,
    hI3.integral_fun_mul_eq_mul_integral (hindPos_lp 1).aestronglyMeasurable
      hY_int3.aestronglyMeasurable,
    hEX3, hEY1, hEY2, hEY3]
  linarith

/-- **Shreve's identical-quadratic-variation counterexample on Wiener space**: there exist
genuine nonconstant continuous martingales `M` and `N = -M` on the canonical Wiener space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` starting at `M 0 = N 0 = 0`, sharing the exact
same predictable quadratic variation `A`, yet having distinct marginal laws at time `2`
(`Measure.map (M 2) P ≠ Measure.map (N 2) P`) and distinct path laws. -/
theorem exists_continuous_martingales_eq_predictableQuadVar_ne_law :
    ∃ (mΩ : MeasurableSpace (ℕ → C(unitInterval, ℝ)))
      (P : Measure (ℕ → C(unitInterval, ℝ))) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ)
      (M N A : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ),
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ ω, M 0 ω = 0 ∧ N 0 ω = 0) ∧
      (∀ ω, Continuous (fun t ↦ M t ω) ∧ Continuous (fun t ↦ N t ω)) ∧
      Martingale M ℱ P ∧ Martingale N ℱ P ∧
      IsPredictableQuadVar ℱ P M A ∧ IsPredictableQuadVar ℱ P N A ∧
      Measure.map (M 2) P ≠ Measure.map (N 2) P ∧
      Measure.map (fun ω t ↦ M t ω) P ≠ Measure.map (fun ω t ↦ N t ω) P := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  have : IsProbabilityMeasure P :=
    (isPreBrownianReal_gluedWienerProcess.hasLaw_eval 0).isProbabilityMeasure
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hmeas
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall fun ω ↦ continuous_gluedWienerProcess ω
  let τ : ℕ → ℝ≥0 := fun j ↦ match j with | 0 => 0 | 1 => 1 | _ => 2
  have hτ : MonotoneOn τ (Set.Iic 2) := by
    intro i hi j hj hij
    have hi2 : i ≤ 2 := hi
    have hj2 : j ≤ 2 := hj
    interval_cases i <;> interval_cases j <;> dsimp only [τ] <;> norm_num at hij ⊢
  let indPos : Ω → ℝ := (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ∘ W 1
  have hindPos_sm : StronglyMeasurable[ℱ 1] indPos :=
    ((stronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Ioi).comp_measurable
      (hW.adapted 1)
  have hindPos_bdd (ω : Ω) : ‖indPos ω‖ ≤ 1 := by
    dsimp only [indPos, Function.comp_def]
    by_cases h : W 1 ω ∈ Ioi (0 : ℝ) <;> simp [h]
  have hindPos_lp (p : ℝ≥0∞) : MemLp indPos p P :=
    MemLp.of_bound (hindPos_sm.mono (ℱ.le 1)).aestronglyMeasurable 1 (.of_forall hindPos_bdd)
  let a : ℕ → Ω → ℝ := fun j ↦ if j = 0 then fun _ ↦ (1 : ℝ) else indPos
  have ha_sm : ∀ j < 2, StronglyMeasurable[ℱ (τ j)] (a j) := by
    intro j hj
    interval_cases j
    · exact stronglyMeasurable_const
    · exact hindPos_sm
  have ha_lp : ∀ j < 2, MemLp (a j) 2 P := by
    intro j hj
    interval_cases j
    · exact memLp_const 1
    · exact hindPos_lp 2
  let H : ℝ≥0 → Ω → ℝ := simpleHolding τ 2 a
  have hH : BrownianIntegrable ℱ P H := brownianIntegrable_simpleHolding (P := P) ha_sm ha_lp
  let M : ℝ≥0 → Ω → ℝ := simpleGains τ 2 a W
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ -M t ω
  let A : ℝ≥0 → Ω → ℝ := itoQuadVar H
  have hM_zero (ω : Ω) : M 0 ω = 0 := by
    simp [M, simpleGains_def, τ]
  have hM_cont (ω : Ω) : Continuous (fun t ↦ M t ω) := by
    have hcW := continuous_gluedWienerProcess ω
    have hMeq : (fun t ↦ M t ω) = fun t ↦
        ∑ j ∈ Finset.range 2, a j ω * (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) := by
      ext t; exact simpleGains_def τ 2 a W t ω
    rw [hMeq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    exact (continuous_const.mul ((hcW.comp (continuous_const.min continuous_id)).sub
      (hcW.comp (continuous_const.min continuous_id)))).add
      (continuous_const.mul ((hcW.comp (continuous_const.min continuous_id)).sub
        (hcW.comp (continuous_const.min continuous_id))))
  have hM_sa : StronglyAdapted ℱ M := fun t ↦ by
    have hMt : M t = fun ω ↦
        ∑ j ∈ Finset.range 2, a j ω * (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) := by
      ext ω; exact simpleGains_def τ 2 a W t ω
    rw [hMt]
    refine Finset.stronglyMeasurable_fun_sum (Finset.range 2) fun j hj ↦ ?_
    have hj2 : j < 2 := Finset.mem_range.mp hj
    have hτ_le : min (τ j) t ≤ t := min_le_right (τ j) t
    have hτ1_le : min (τ (j + 1)) t ≤ t := min_le_right (τ (j + 1)) t
    by_cases hjt : τ j ≤ t
    · exact ((ha_sm j hj2).mono (ℱ.mono hjt)).mul
        (((hW.adapted _).stronglyMeasurable.mono (ℱ.mono hτ1_le)).sub
          ((hW.adapted _).stronglyMeasurable.mono (ℱ.mono hτ_le)))
    · have ht_lt : t < τ j := lt_of_not_ge hjt
      have hτ_step : τ j ≤ τ (j + 1) :=
        hτ (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ j)
      have h0 : (fun ω ↦ a j ω * (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω)) = 0 := by
        ext ω
        rw [min_eq_right (ht_lt.le.trans hτ_step), min_eq_right ht_lt.le, sub_self, mul_zero]
        rfl
      rw [h0]; exact stronglyMeasurable_const
  have hM_indist : hW.itoIntegral H ≡ᵐ[P] M := hW.itoIntegral_simpleHolding_indist hc hτ ha_sm ha_lp
  have hM_mart : Martingale M ℱ P :=
    (hW.martingale_itoIntegral hc hH).congr hM_sa fun t ↦ hM_indist.ae_eq_eval t
  have hN_mart : Martingale N ℱ P := hM_mart.neg
  have hM_qv : IsPredictableQuadVar ℱ P M A :=
    (hW.isPredictableQuadVar_itoIntegral hc hH).congr
      (isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted
      ((ae_continuous_itoQuadVar hH.locallyBrownianIntegrable).and
        (ae_monotone_itoQuadVar hH.locallyBrownianIntegrable))
      (fun t ↦ hM_indist.ae_eq_eval t) (fun _ ↦ EventuallyEq.rfl) (fun t ↦ (hM_sa t).pow 2)
  have hN_qv : IsPredictableQuadVar ℱ P N A := by
    rw [isPredictableQuadVar_iff]
    refine ⟨hM_qv.stronglyAdapted, hM_qv.integrable, hM_qv.zero_ae_eq,
      hM_qv.ae_continuous_and_monotone, ?_⟩
    simpa only [N, neg_sq] using hM_qv.martingale_sq_sub
  -- Evaluate M 2 explicitly in terms of X = W 1 and Y = W 2 - W 1
  let X : Ω → ℝ := W 1
  let Y : Ω → ℝ := W 2 - W 1
  have hM2_eq (ω : Ω) : M 2 ω = X ω + indPos ω * Y ω := by
    have hW0 : W 0 ω = 0 := gluedWienerProcess_zero ω
    simp [M, simpleGains_def, Finset.sum_range_succ, τ, a, X, Y, hW0]
  have hX_law : HasLaw X (gaussianReal 0 1) P := hW.hasLaw_eval 1
  have hY_law : HasLaw Y (gaussianReal 0 1) P := by
    have h21 : (2 : ℝ≥0) - 1 = 1 := by ext; norm_num
    simpa only [h21] using
      hW.toIsPreBrownianReal.hasLaw_sub_of_le (by norm_num : (1 : ℝ≥0) ≤ 2)
  have hXY_indep : IndepFun X Y P :=
    (indep_of_indep_of_le_right (hW.indep_sub (by norm_num : (1 : ℝ≥0) ≤ 2))
      (hW.adapted 1).comap_le).symm
  have hEM2_pos : 0 < ∫ ω, M 2 ω ^ 3 ∂P := by
    simp_rw [hM2_eq]
    exact integral_skew_gaussian_cube_pos hX_law hY_law hXY_indep
  have hEN2_neg : ∫ ω, N 2 ω ^ 3 ∂P < 0 := by
    have hneg : ∫ ω, N 2 ω ^ 3 ∂P = -∫ ω, M 2 ω ^ 3 ∂P := by
      simp_rw [N, show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) from fun x ↦ by ring, integral_neg]
    linarith
  have hne_map2 : Measure.map (M 2) P ≠ Measure.map (N 2) P := by
    intro hmap
    have hM2_m : AEMeasurable (M 2) P := ((hM_sa 2).mono (ℱ.le 2)).aemeasurable
    have hN2_m : AEMeasurable (N 2) P := (((hM_sa 2).neg).mono (ℱ.le 2)).aemeasurable
    have h1 := integral_map hM2_m (continuous_pow 3).aestronglyMeasurable
    have h2 := integral_map hN2_m (continuous_pow 3).aestronglyMeasurable
    rw [hmap] at h1
    linarith
  have hne_path : Measure.map (fun ω t ↦ M t ω) P ≠ Measure.map (fun ω t ↦ N t ω) P := by
    intro hpath
    apply hne_map2
    have hmM : Measurable (fun ω t ↦ M t ω) :=
      measurable_pi_iff.mpr fun t ↦ ((hM_sa t).mono (ℱ.le t)).measurable
    have hmN : Measurable (fun ω t ↦ N t ω) :=
      measurable_pi_iff.mpr fun t ↦ (((hM_sa t).neg).mono (ℱ.le t)).measurable
    have h1 := Measure.map_map (measurable_pi_apply (2 : ℝ≥0)) hmM (μ := P)
    have h2 := Measure.map_map (measurable_pi_apply (2 : ℝ≥0)) hmN (μ := P)
    exact h1.symm.trans ((congrArg (Measure.map (fun f : ℝ≥0 → ℝ ↦ f 2)) hpath).trans h2)
  exact ⟨inferInstance, P, inferInstance, ℱ, M, N, A, inferInstance,
    fun ω ↦ ⟨hM_zero ω, by simp [N, hM_zero ω]⟩,
    fun ω ↦ ⟨hM_cont ω, (hM_cont ω).neg⟩,
    hM_mart, hN_mart, hM_qv, hN_qv, hne_map2, hne_path⟩

end IdenticalQuadVarDistinctLaw

/-! ### Part 2: Finite-BMO unbounded discrete-time martingale (Protter) -/

section BoundedBMO

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `HasBoundedBMO ℱ P M C` states that on a finite measure space `(Ω, P)`, the integrable
discrete-time process `M : ℕ → Ω → ℝ` has conditional oscillation bounded by `C ≥ 0` in
`BMO₁(ℱ, P)`: for all `n ≤ N`, `P[|M N - M (n - 1)| | ℱ n] ≤ C` `P`-almost everywhere
(with `M (-1) := 0`). -/
def HasBoundedBMO (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (M : ℕ → Ω → ℝ) (C : ℝ) : Prop :=
  IsFiniteMeasure P ∧ 0 ≤ C ∧ (∀ n, Integrable (M n) P) ∧
    ∀ n N : ℕ, n ≤ N →
      ∀ᵐ ω ∂P, P[fun ω' ↦ |M N ω' - (if n = 0 then 0 else M (n - 1) ω')| | ℱ n] ω ≤ C

/-- Definitional unfolding of `HasBoundedBMO`. -/
theorem hasBoundedBMO_def {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {M : ℕ → Ω → ℝ} {C : ℝ} :
    HasBoundedBMO ℱ P M C =
      (IsFiniteMeasure P ∧ 0 ≤ C ∧ (∀ n, Integrable (M n) P) ∧
        ∀ n N : ℕ, n ≤ N →
          ∀ᵐ ω ∂P, P[fun ω' ↦ |M N ω' - (if n = 0 then 0 else M (n - 1) ω')| | ℱ n] ω ≤ C) := by
  rfl

/-- `simp` / `grind` characterization of `HasBoundedBMO`. -/
@[simp, grind =] theorem hasBoundedBMO_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {M : ℕ → Ω → ℝ} {C : ℝ} :
    HasBoundedBMO ℱ P M C ↔
      IsFiniteMeasure P ∧ 0 ≤ C ∧ (∀ n, Integrable (M n) P) ∧
        ∀ n N : ℕ, n ≤ N →
          ∀ᵐ ω ∂P, P[fun ω' ↦ |M N ω' - (if n = 0 then 0 else M (n - 1) ω')| | ℱ n] ω ≤ C := by
  rfl

/-- Every uniformly `L^∞`-bounded adapted process with `|M n| ≤ B` a.s. belongs to `BMO₁`
with constant `2 * B`. -/
theorem hasBoundedBMO_of_ae_bdd {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hM_meas : ∀ n, AEStronglyMeasurable (M n) P) (hM_bdd : ∀ n, ∀ᵐ ω ∂P, |M n ω| ≤ B) :
    HasBoundedBMO ℱ P M (2 * B) := by
  refine ⟨inferInstance, by linarith,
    fun n ↦ Integrable.of_bound (hM_meas n) B (hM_bdd n), fun n N _ ↦ ?_⟩
  let g : Ω → ℝ := fun ω ↦ |M N ω - (if n = 0 then 0 else M (n - 1) ω)|
  have hg_le : ∀ᵐ ω ∂P, g ω ≤ 2 * B := by
    by_cases hn : n = 0
    · filter_upwards [hM_bdd N] with ω hN
      simp only [g, hn, ↓reduceIte, sub_zero]
      linarith
    · filter_upwards [hM_bdd N, hM_bdd (n - 1)] with ω hN hn1
      simp only [g, hn, ↓reduceIte]
      calc |M N ω - M (n - 1) ω| ≤ |M N ω| + |M (n - 1) ω| := abs_sub _ _
        _ ≤ B + B := add_le_add hN hn1
        _ = 2 * B := by ring
  have hg_int : Integrable g P := by
    have hsub_meas : AEStronglyMeasurable
        (fun ω ↦ M N ω - (if n = 0 then 0 else M (n - 1) ω)) P := by
      by_cases hn : n = 0
      · simpa only [hn, ↓reduceIte, sub_zero] using hM_meas N
      · simp only [hn, ↓reduceIte]; exact (hM_meas N).sub (hM_meas (n - 1))
    refine Integrable.of_bound hsub_meas.norm (2 * B) (hg_le.mono fun ω hω ↦ ?_)
    simpa only [g, Real.norm_eq_abs, abs_abs] using hω
  have hmono : P[g | ℱ n] ≤ᵐ[P] P[fun _ ↦ 2 * B | ℱ n] :=
    condExp_mono hg_int (integrable_const (2 * B)) hg_le
  filter_upwards [hmono] with ω hω
  rwa [condExp_const (ℱ.le n) (2 * B)] at hω

private def geomHalfPMF : PMF ℕ :=
  ⟨fun k ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1), CompleteLattice.summable.hasSum_iff.mpr <| by
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private def geomTailFiltration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) where
  seq n :=
    { MeasurableSet' := fun s ↦ ∀ k, n ≤ k → (k ∈ s ↔ n ∈ s)
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs k hk ↦ not_congr (hs k hk)
      measurableSet_iUnion := fun f hf k hk ↦ by simp_rw [Set.mem_iUnion, fun i ↦ hf i k hk] }
  mono' _ _ hij _ hs k hk := (hs k (hij.trans hk)).trans (hs _ hij).symm
  le' _ _ _ := MeasurableSet.of_discrete

private def geomBMOMart (n k : ℕ) : ℝ :=
  if k < n then (k : ℝ) - 1 else (n : ℝ)

private lemma geomHalf_tail_real (n : ℕ) :
    geomHalfPMF.toMeasure.real {k : ℕ | n ≤ k} = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    have hu : {k : ℕ | 0 ≤ k} = Set.univ := by ext; simp
    rw [hu]; simp
  | succ m ih =>
    have hsplit : {k : ℕ | m ≤ k} = ({m} : Set ℕ) ∪ {k : ℕ | m + 1 ≤ k} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega
    have hdisj : Disjoint ({m} : Set ℕ) {k : ℕ | m + 1 ≤ k} :=
      Set.disjoint_singleton_left.mpr (by simp)
    have hu := measureReal_union hdisj MeasurableSet.of_discrete (μ := geomHalfPMF.toMeasure)
    rw [← hsplit, ih] at hu
    have hsing : geomHalfPMF.toMeasure.real {m} = (1 / 2 : ℝ) ^ (m + 1) := by
      rw [Measure.real, geomHalfPMF.toMeasure_apply_singleton m MeasurableSet.of_discrete]
      change ((1 / 2 : ℝ≥0∞) ^ (m + 1)).toReal = (1 / 2 : ℝ) ^ (m + 1)
      simp
    rw [hsing] at hu
    linarith [pow_succ (1 / 2 : ℝ) m]

private lemma geomBMOMart_integrable (n : ℕ) :
    Integrable (geomBMOMart n) geomHalfPMF.toMeasure :=
  Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (n + 1 : ℝ) <|
    Filter.Eventually.of_forall fun k ↦ by
      simp only [geomBMOMart, Real.norm_eq_abs]
      split_ifs with h
      · rw [abs_le]; constructor <;> linarith [show (k : ℝ) < n by exact_mod_cast h]
      · rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith

private lemma geomBMOMart_isMartingale :
    Martingale geomBMOMart geomTailFiltration geomHalfPMF.toMeasure := by
  let μ := geomHalfPMF.toMeasure
  have hadp : StronglyAdapted geomTailFiltration geomBMOMart := fun n ↦
    Measurable.stronglyMeasurable fun U _ k hk ↦ by simp [geomBMOMart, not_lt_of_ge hk]
  refine martingale_of_setIntegral_eq_succ hadp geomBMOMart_integrable fun n s hs ↦ ?_
  symm
  rw [← sub_eq_zero, ← integral_sub (geomBMOMart_integrable (n + 1)).integrableOn
    (geomBMOMart_integrable n).integrableOn]
  by_cases hn : n ∈ s
  · have h_eq : ∀ k ∈ s, geomBMOMart (n + 1) k - geomBMOMart n k =
        ({k' : ℕ | n + 1 ≤ k'}.indicator (fun _ ↦ (1 : ℝ)) k -
         ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k) := by
      intro k _
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · simp [geomBMOMart, hlt, Nat.lt_succ_of_lt hlt, not_lt_of_ge hlt.le, hlt.ne]
      · simp [geomBMOMart]
      · have hge1 : n + 1 ≤ k := hgt
        simp [geomBMOMart, not_lt_of_ge hge1, not_lt_of_ge hgt.le, hgt.ne', hgt]
    rw [setIntegral_congr_fun MeasurableSet.of_discrete h_eq,
      integral_sub ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).integrableOn
        ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).integrableOn,
      setIntegral_indicator MeasurableSet.of_discrete,
      setIntegral_indicator MeasurableSet.of_discrete,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    have hsub1 : s ∩ {k' : ℕ | n + 1 ≤ k'} = {k' : ℕ | n + 1 ≤ k'} :=
      Set.inter_eq_right.mpr fun k hk ↦ (hs k (Nat.le_of_succ_le hk)).mpr hn
    have hsub2 : s ∩ ({n} : Set ℕ) = {n} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hn)
    have hsing : μ.real {n} = (1 / 2 : ℝ) ^ (n + 1) := by
      rw [Measure.real, geomHalfPMF.toMeasure_apply_singleton n MeasurableSet.of_discrete]
      change ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal = (1 / 2 : ℝ) ^ (n + 1)
      simp
    rw [hsub1, hsub2, geomHalf_tail_real (n + 1), hsing, sub_self]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun k hks ↦ ?_
    have hlt : k < n := not_le.mp fun hle ↦ hn ((hs k hle).mp hks)
    simp [geomBMOMart, hlt, Nat.lt_succ_of_lt hlt]

private lemma geomBMOMart_step_bound {n N k : ℕ} (hnN : n ≤ N) :
    |geomBMOMart N k - (if n = 0 then 0 else geomBMOMart (n - 1) k)| ≤
      1 + ∑ m ∈ Finset.Ico n N, ({j : ℕ | m ≤ j}.indicator (fun _ ↦ (1 : ℝ)) k) := by
  have htel : geomBMOMart N k - geomBMOMart n k =
      ∑ m ∈ Finset.Ico n N, (geomBMOMart (m + 1) k - geomBMOMart m k) := by
    simpa [Finset.sum_apply] using congr_fun (Finset.sum_Ico_sub geomBMOMart hnN).symm k
  have h1 : |geomBMOMart n k - (if n = 0 then 0 else geomBMOMart (n - 1) k)| ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [geomBMOMart]
    · have hpred : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred (Nat.pos_of_ne_zero hn0)
      simp only [hn0, ↓reduceIte, geomBMOMart]
      split_ifs with hkn hkn1
      · norm_num
      · have hkeq : k = n - 1 := by omega
        subst hkeq; rw [hpred]; norm_num
      · omega
      · rw [hpred]; norm_num
  calc |geomBMOMart N k - (if n = 0 then 0 else geomBMOMart (n - 1) k)|
      ≤ |geomBMOMart n k - (if n = 0 then 0 else geomBMOMart (n - 1) k)| +
          |geomBMOMart N k - geomBMOMart n k| := by
        simpa using abs_add_le
          (geomBMOMart n k - (if n = 0 then 0 else geomBMOMart (n - 1) k))
          (geomBMOMart N k - geomBMOMart n k)
    _ ≤ 1 + ∑ m ∈ Finset.Ico n N, |geomBMOMart (m + 1) k - geomBMOMart m k| := by
        rw [htel]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = 1 + ∑ m ∈ Finset.Ico n N, ({j : ℕ | m ≤ j}.indicator (fun _ ↦ (1 : ℝ)) k) := by
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [geomBMOMart, Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> try omega
        · simp
        · have : k = m := by omega
          subst this; norm_num
        · norm_num

private lemma geomBMOMart_osc_integrable (n N : ℕ) :
    Integrable (fun k ↦ |geomBMOMart N k - (if n = 0 then 0 else geomBMOMart (n - 1) k)|)
      geomHalfPMF.toMeasure := by
  have hsub : Integrable (fun k ↦ geomBMOMart N k -
      (if n = 0 then 0 else geomBMOMart (n - 1) k)) geomHalfPMF.toMeasure := by
    by_cases hn : n = 0
    · simpa [hn] using geomBMOMart_integrable N
    · simpa [hn, Pi.sub_def] using
        (geomBMOMart_integrable N).sub (geomBMOMart_integrable (n - 1))
  exact hsub.norm

private lemma geomBMOMart_setIntegral_bmo {n N : ℕ} (hnN : n ≤ N) {s : Set ℕ}
    (hs : MeasurableSet[geomTailFiltration n] s) :
    ∫ k in s, |geomBMOMart N k - (if n = 0 then 0 else geomBMOMart (n - 1) k)|
      ∂geomHalfPMF.toMeasure ≤ 3 * geomHalfPMF.toMeasure.real s := by
  let μ := geomHalfPMF.toMeasure
  by_cases hns : n ∈ s
  · let u : ℕ → ℝ := fun k ↦
      1 + ∑ m ∈ Finset.Ico n N, ({j : ℕ | m ≤ j}.indicator (fun _ ↦ (1 : ℝ)) k)
    have hu_int : Integrable u μ := (integrable_const 1).add <|
      integrable_finsetSum _ fun _ _ ↦ (integrable_const (1 : ℝ)).indicator
        MeasurableSet.of_discrete
    calc ∫ k in s, _ ∂μ ≤ ∫ k in s, u k ∂μ :=
          setIntegral_mono_on (geomBMOMart_osc_integrable n N).integrableOn hu_int.integrableOn
            MeasurableSet.of_discrete fun _ _ ↦ geomBMOMart_step_bound hnN
      _ ≤ μ.real s + ∑ m ∈ Finset.Ico n N, ((1 / 2 : ℝ) ^ m) := by
          rw [integral_add (integrable_const 1).integrableOn (integrable_finsetSum _ fun _ _ ↦
              (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).integrableOn,
            setIntegral_const, smul_eq_mul, mul_one, integral_finsetSum _ fun _ _ ↦
              ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete).integrableOn]
          gcongr with m _
          rw [setIntegral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
            mul_one]
          exact (measureReal_mono Set.inter_subset_right).trans_eq (geomHalf_tail_real m)
      _ ≤ μ.real s + 2 * (1 / 2 : ℝ) ^ n := by
          gcongr
          rw [Finset.sum_Ico_eq_sum_range, show ∑ j ∈ Finset.range (N - n), (1 / 2 : ℝ) ^ (n + j) =
            (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.range (N - n), (1 / 2 : ℝ) ^ j by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_add _ _ _,
            geom_sum_eq (by norm_num), show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N - n),
            pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
      _ ≤ 3 * μ.real s := by
          linarith [(geomHalf_tail_real n).symm.le.trans
            (measureReal_mono (μ := μ) (fun k hk ↦ (hs k hk).mpr hns))]
  · calc ∫ k in s, _ ∂μ ≤ ∫ _k in s, (3 : ℝ) ∂μ :=
          setIntegral_mono_on (geomBMOMart_osc_integrable n N).integrableOn
            (integrable_const 3).integrableOn MeasurableSet.of_discrete fun k hks ↦ by
            have hlt : k < n := not_le.mp fun hle ↦ hns ((hs k hle).mp hks)
            refine (geomBMOMart_step_bound hnN).trans ?_
            have h0 :
                ∑ m ∈ Finset.Ico n N, ({j : ℕ | m ≤ j}.indicator (fun _ ↦ (1 : ℝ)) k) = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                simp [Set.indicator_of_notMem,
                  not_le_of_gt (hlt.trans_le (Finset.mem_Ico.mp hm).1)]
            linarith
      _ = 3 * μ.real s := by simp [mul_comm]

private lemma geomBMOMart_hasBoundedBMO :
    HasBoundedBMO geomTailFiltration geomHalfPMF.toMeasure geomBMOMart 3 := by
  refine ⟨inferInstance, by norm_num, geomBMOMart_integrable, fun n N hnN ↦ ?_⟩
  let μ := geomHalfPMF.toMeasure
  let g : ℕ → ℝ := fun k ↦ |geomBMOMart N k - (if n = 0 then 0 else geomBMOMart (n - 1) k)|
  suffices h : 0 ≤ᵐ[μ.trim (geomTailFiltration.le n)]
      ((fun _ : ℕ ↦ (3 : ℝ)) - μ[g | geomTailFiltration n]) by
    filter_upwards [ae_le_of_ae_le_trim h] with ω hω using sub_nonneg.mp hω
  refine ae_nonneg_of_forall_setIntegral_nonneg
    (((integrable_const 3).sub integrable_condExp).trim _
      (stronglyMeasurable_const.sub stronglyMeasurable_condExp)) fun s hs _ ↦ ?_
  rw [← setIntegral_trim _ (stronglyMeasurable_const.sub stronglyMeasurable_condExp) hs,
    Pi.sub_def, integral_sub (integrable_const 3).integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp (geomTailFiltration.le n) (geomBMOMart_osc_integrable n N) hs,
    setIntegral_const, smul_eq_mul, mul_comm, sub_nonneg]
  exact geomBMOMart_setIntegral_bmo hnN hs

/-- **Protter's finite-`BMO` unbounded martingale**: on the geometric probability space `(ℕ, P)`
(`Nontrivial ℕ`), there exists a discrete-time martingale `M` with `HasBoundedBMO ℱ P M 3`
(while `¬ HasBoundedBMO ℱ P M 0`) that is not uniformly bounded in `L^∞(P)`. -/
theorem exists_martingale_finite_bmo_not_uniformly_bounded :
    ∃ (mΩ : MeasurableSpace ℕ) (P : @Measure ℕ mΩ) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (M : ℕ → ℕ → ℝ),
      Nontrivial ℕ ∧
      Martingale M ℱ P ∧
      HasBoundedBMO ℱ P M 3 ∧
      ¬ HasBoundedBMO ℱ P M 0 ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ∀ᵐ ω ∂P, |M n ω| ≤ C := by
  refine ⟨inferInstance, geomHalfPMF.toMeasure, inferInstance, geomTailFiltration, geomBMOMart,
    inferInstance, geomBMOMart_isMartingale, geomBMOMart_hasBoundedBMO, ?_, ?_⟩
  · rintro ⟨_, _, _, h0⟩
    have h1 := h0 1 1 le_rfl
    have heq : (fun ω : ℕ ↦ |geomBMOMart 1 ω - geomBMOMart 0 ω|) = fun _ ↦ (1 : ℝ) := by
      ext k; rcases k with _ | k <;> simp [geomBMOMart]
    have hce : geomHalfPMF.toMeasure[fun ω ↦
        |geomBMOMart 1 ω - (if (1 : ℕ) = 0 then 0 else geomBMOMart (1 - 1) ω)| |
        geomTailFiltration 1] = fun _ ↦ (1 : ℝ) := by
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, heq]
      exact condExp_const (geomTailFiltration.le 1) (1 : ℝ)
    rw [hce] at h1
    have hcontra : ∀ᵐ _ : ℕ ∂geomHalfPMF.toMeasure, False := h1.mono fun _ h ↦ by linarith
    simp [ae_iff] at hcontra
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    have hge := ae_iff.mp (hC n)
    have hsub : ({n} : Set ℕ) ⊆ {ω : ℕ | ¬|geomBMOMart n ω| ≤ C} := by
      intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω
      simp only [Set.mem_ofPred_eq, not_le, geomBMOMart, lt_irrefl, ↓reduceIte]
      exact lt_of_lt_of_le ((le_max_left C 0).trans_lt hn) (le_abs_self _)
    have hzero : geomHalfPMF.toMeasure {n} = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq hge) bot_le
    rw [geomHalfPMF.toMeasure_apply_singleton n MeasurableSet.of_discrete] at hzero
    exact pow_ne_zero (n + 1) (by norm_num) hzero

end BoundedBMO

/-! ### Part 3: A martingale that is not Markov (Shreve) -/

section NonMarkovMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsDiscreteMarkov ℱ P X` states that on a finite measure space `(Ω, P)`, the `ℱ`-adapted
discrete-time real process `X : ℕ → Ω → ℝ` satisfies the one-step Markov property relative to
`(ℱ, P)`: for every `n : ℕ` and measurable set `B ⊆ ℝ`,
`P[1_{X_{n+1} ∈ B} | ℱ n] =ᵐ[P] P[1_{X_{n+1} ∈ B} | σ(X_n)]`. -/
def IsDiscreteMarkov (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  IsFiniteMeasure P ∧ StronglyAdapted ℱ X ∧
    ∀ (n : ℕ) (B : Set ℝ), MeasurableSet B →
      P[(X (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[P]
        P[(X (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (X n) inferInstance]

/-- Definitional unfolding of `IsDiscreteMarkov`. -/
theorem isDiscreteMarkov_def {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {X : ℕ → Ω → ℝ} :
    IsDiscreteMarkov ℱ P X =
      (IsFiniteMeasure P ∧ StronglyAdapted ℱ X ∧
        ∀ (n : ℕ) (B : Set ℝ), MeasurableSet B →
          P[(X (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[P]
            P[(X (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap (X n) inferInstance]) := by
  rfl

/-- `simp` / `grind` characterization of `IsDiscreteMarkov`. -/
@[simp, grind =] theorem isDiscreteMarkov_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} :
    IsDiscreteMarkov ℱ P X ↔
      IsFiniteMeasure P ∧ StronglyAdapted ℱ X ∧
        ∀ (n : ℕ) (B : Set ℝ), MeasurableSet B →
          P[(X (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[P]
            P[(X (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap (X n) inferInstance] := by
  rfl

/-- Any adapted process on a finite measure space whose filtration equals the single-time σ-algebra
`σ(X_n)` at every step `n` satisfies `IsDiscreteMarkov` (a positive witness criterion). -/
theorem isDiscreteMarkov_of_eq_comap {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (h : ∀ n, ℱ n = MeasurableSpace.comap (X n) inferInstance) :
    IsDiscreteMarkov ℱ P X :=
  ⟨inferInstance, hX, fun n B _ ↦ by rw [h n]⟩

/-- **Shreve's non-Markov martingale**: on the uniform probability space `Bool × Bool`
(`Nontrivial`), there exists a discrete-time martingale `X` relative to `ℱ` that fails
`IsDiscreteMarkov ℱ P X`, together with a positive constant-martingale witness satisfying
`IsDiscreteMarkov`. -/
theorem exists_martingale_not_isDiscreteMarkov :
    ∃ (mΩ : MeasurableSpace (Bool × Bool)) (P : @Measure (Bool × Bool) mΩ)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ mΩ) (X Y : ℕ → Bool × Bool → ℝ),
      Nontrivial (Bool × Bool) ∧
      Martingale X ℱ P ∧ ¬ IsDiscreteMarkov ℱ P X ∧
      Martingale Y ℱ P ∧ IsDiscreteMarkov ℱ P Y := by
  let P : Measure (Bool × Bool) :=
    (4⁻¹ : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
      Measure.dirac (false, true) + Measure.dirac (false, false))
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) :=
    { seq := fun n ↦ match n with
        | 0 => MeasurableSpace.comap Prod.fst inferInstance
        | _ + 1 => inferInstance
      mono' := fun i j hij ↦ by
        cases i with
        | zero =>
          cases j with
          | zero => exact le_rfl
          | succ _ => exact measurable_fst.comap_le
        | succ _ =>
          cases j with
          | zero => omega
          | succ _ => exact le_rfl
      le' := fun n ↦ by
        cases n with
        | zero => exact measurable_fst.comap_le
        | succ _ => exact le_rfl }
  let X : ℕ → Bool × Bool → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | _ + 1 => match ω with
      | (true, true) => 1
      | (true, false) => -1
      | (false, _) => 0
  let Y : ℕ → Bool × Bool → ℝ := fun _ _ ↦ 0
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, smul_apply, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply_of_mem,
      Set.mem_univ, smul_eq_mul, (by norm_num : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4)]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hP_singleton (x : Bool × Bool) : P.real {x} = 1 / 4 := by
    rcases x with ⟨_ | _, _ | _⟩ <;>
      simp only [Measure.real, smul_add, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
        Prod.mk.injEq, Bool.true_eq_false, and_self, not_false_eq_true, Set.indicator_of_notMem,
        smul_eq_mul, mul_zero, and_true, add_zero, and_false, Set.indicator_of_mem, Pi.one_apply,
        mul_one, zero_add, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, P,
        Bool.false_eq_true]
  have hint (h : Bool × Bool → ℝ) : ∫ x, h x ∂P =
      (1 / 4) * (h (true, true) + h (true, false) + h (false, true) + h (false, false)) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hP_singleton, smul_eq_mul]
    ring
  have hset_int (S : Set (Bool × Bool)) (h : Bool × Bool → ℝ) : ∫ x in S, h x ∂P =
      (1 / 4) * (S.indicator h (true, true) + S.indicator h (true, false) +
                 S.indicator h (false, true) + S.indicator h (false, false)) := by
    rw [← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet S), hint]
  have hX_mart : Martingale X ℱ P := by
    have h_adapted : StronglyAdapted ℱ X := fun n ↦ by
      cases n with
      | zero => exact stronglyMeasurable_const
      | succ _ => exact StronglyMeasurable.of_discrete
    refine ⟨h_adapted, fun i j hij ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i)
      Integrable.of_finite (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_
      (h_adapted i).aestronglyMeasurable).symm
    intro s hs _
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ _ =>
        rcases hs with ⟨t, _, rfl⟩
        rw [hset_int, hset_int]
        by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;>
          simp only [one_div, Set.mem_preimage, ht, Set.indicator_of_mem, add_zero, hf, mul_zero,
            add_neg_cancel, X, not_false_eq_true, Set.indicator_of_notMem]
    | succ _ =>
      cases j with
      | zero => omega
      | succ _ => rfl
  have hX_not_markov : ¬ IsDiscreteMarkov ℱ P X := by
    rintro ⟨_, _, hmarkov⟩
    have hfg := hmarkov 0 {1} (measurableSet_singleton 1)
    set f : Bool × Bool → ℝ := (X 1 ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ))
    set g : Bool × Bool → ℝ := P[f | MeasurableSpace.comap (X 0) inferInstance]
    have hset : MeasurableSet[MeasurableSpace.comap (X 0) inferInstance]
        (g ⁻¹' {g (true, true)}) :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton _)
    rcases hset with ⟨A, _, hA⟩
    have h0 : (0 : ℝ) ∈ A := by
      have : (true, true) ∈ X 0 ⁻¹' A := hA.symm ▸ Set.mem_singleton _
      simpa [X] using this
    have hg_const : ∀ ω : Bool × Bool, g ω = g (true, true) := fun ω ↦ by
      have : ω ∈ X 0 ⁻¹' A := by simp only [h0, Set.preimage_const_of_mem, Set.mem_univ, X]
      rw [hA] at this
      exact this
    have hfg_int : ∀ S : Set (Bool × Bool), MeasurableSet[ℱ 0] S →
        ∫ x in S, f x ∂P = ∫ x in S, g x ∂P := by
      intro S hS
      rw [← setIntegral_condExp (ℱ.le 0) Integrable.of_finite hS]
      exact setIntegral_congr_ae (DiscreteMeasurableSpace.forall_measurableSet S)
        (hfg.mono fun _ h _ ↦ h)
    have h1 : ∫ x in Prod.fst ⁻¹' {true}, f x ∂P = ∫ x in Prod.fst ⁻¹' {true}, g x ∂P :=
      hfg_int _ ⟨{true}, measurableSet_singleton _, rfl⟩
    have h2 : ∫ x in Prod.fst ⁻¹' {false}, f x ∂P = ∫ x in Prod.fst ⁻¹' {false}, g x ∂P :=
      hfg_int _ ⟨{false}, measurableSet_singleton _, rfl⟩
    rw [hset_int, hset_int] at h1 h2
    norm_num [f, X, hg_const] at h1 h2
    linarith
  have hY_mart : Martingale Y ℱ P := martingale_const ℱ P (0 : ℝ)
  have hY_markov : IsDiscreteMarkov ℱ P Y := by
    refine ⟨⟨by rw [hP_prob.measure_univ]; exact ENNReal.one_lt_top⟩,
      fun _ ↦ stronglyMeasurable_const, fun n B _ ↦ ?_⟩
    by_cases h0 : (0 : ℝ) ∈ B
    · have hind : (Y (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [Y, h0]
      rw [hind, condExp_const (ℱ.le n), condExp_const measurable_const.comap_le]
    · have hind : (Y (n + 1) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp [Y, h0]
      rw [hind, condExp_const (ℱ.le n), condExp_const measurable_const.comap_le]
  exact ⟨inferInstance, P, hP_prob, ℱ, X, Y, inferInstance,
    hX_mart, hX_not_markov, hY_mart, hY_markov⟩

end NonMarkovMartingale

end ProbabilityTheory

end
